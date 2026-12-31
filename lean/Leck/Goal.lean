import Leck.Inputs
import Leck.Audit
import Lean.Elab.Frontend
import Lean.Compiler.InitAttr
import Lean.Util.CollectLevelParams

namespace Leck
open Lean System

structure Goal where
  levels : List Name
  type : Expr
  /-- Direct references and their originating foundation modules at issuance. -/
  references : Array (Name × Name)
  axioms : Array Name
  deriving Inhabited

/-- Limits on elaborating one reference statement. Omitted values use the pinned Lean defaults. -/
structure GoalLimits where
  maxHeartbeats : Option Nat := none
  maxRecDepth : Option Nat := none
  deriving FromJson, Inhabited

private def unusedName (env : Kernel.Environment) (stem : Name) : Name := Id.run do
  let mut name := stem
  while (env.find? name).isSome do name := name.appendAfter "'"
  return name

/-- Some Lean runtime errors only cross the IO boundary as text. -/
def resourceDiagnostic (text : String) : Bool :=
  (text.toLower.splitOn "\n").any fun line =>
    ["out of memory", "stack overflow", "(deterministic) timeout", "maximum number of heartbeats",
     "maximum recursion depth", "interrupted"].any fun (marker : String) =>
      line.trimAsciiStart.toString.startsWith marker

private def isResourceMessage (msg : MessageData) : BaseIO Bool := do
  if msg.hasTag (fun t => t == `runtime.maxHeartbeats || t == `runtime.maxRecDepth) then return true
  return resourceDiagnostic (← msg.toString)

/-- A standalone term has no enclosing `universe` command. Generalize identifiers in Lean's
    universe syntax without introducing implicit term variables from misspelled declarations. -/
private partial def universeNames (stx : Syntax) (inLevel := false) (names : Array Ident := #[]) : Array Ident := Id.run do
  if inLevel && stx.isIdent then
    if names.any (·.getId == stx.getId) then return names
    return names.push ⟨stx⟩
  let kind := stx.getKind
  let mut result := names
  for h : i in [0:stx.getArgs.size] do
    let level := inLevel || (i == 1 && (kind == ``Parser.Term.sort || kind == ``Parser.Term.type)) ||
      (i == 2 && kind == ``Parser.Term.explicitUniv)
    result := universeNames stx.getArgs[i] level result
  return result

/-- Only checked bodies created while elaborating this term can be substituted. -/
private def portableAuxValue? (env : Environment) (liftRec : Bool) (c : ConstantInfo) : Option Expr :=
  match c with
  | .thmInfo t => some t.value
  | .defnInfo d =>
    if d.safety == .safe && (liftRec || Meta.isMatcherCore env d.name || isSparseCasesOn env d.name)
    then some d.value else none
  | _ => none

/-- Cache generic bodies for this issuance only. Instantiate a body at each occurrence's
    universe levels. Imported declarations retain their identity in the frozen expression. -/
private partial def expandGoalAuxiliaries (base : Kernel.Environment) (elaborated : Environment) (liftRec : Bool)
    (e : Expr) : StateM (NameMap (List Name × Expr)) Expr := do
  let mut changed := false
  for n in e.getUsedConstants do
    if (base.find? n).isSome then continue
    unless (← get).contains n do
      let some decl := elaborated.toKernelEnv.find? n | continue
      let some value := portableAuxValue? elaborated liftRec decl | continue
      let body ← expandGoalAuxiliaries base elaborated liftRec value
      modify (·.insert n (decl.levelParams, body))
    changed := true
  if !changed then return e
  let bodies ← get
  return e.replace fun
    | .const n us => do
      let (params, body) ← bodies.find? n
      return body.instantiateLevelParams params us
    | _ => none

private unsafe def elaborateHeader (env : Environment) (input : Parser.InputContext) (term : Syntax)
    (name : Name) (opts : Options) : IO Elab.Command.State := do
  let cmd : Elab.Command.CommandElabM Unit := do
    let levels := universeNames term
    let id ← if levels.isEmpty then `(declId| $(mkIdent name))
      else `(declId| $(mkIdent name).{$levels,*})
    -- Always elaborate as a `theorem` (not an `axiom`) so Lean 4.36+'s theorem elaborator
    -- assigns identical `Expr.letE.nondep` bits to user-submitted `theorem` declarations
    -- and lifts recursive definitions in a single pass. Its domain is the sole occurrence
    -- of the input.
    let stx ← if env.header.isModule then
      `(command| public theorem $id:declId : ($(⟨term⟩):term) → _root_.True := fun _ => _root_.True.intro)
    else
      `(command| theorem $id:declId : ($(⟨term⟩):term) → _root_.True := fun _ => _root_.True.intro)
    Elab.Command.elabCommandTopLevel stx
  let ctx : Elab.Command.Context := {
    cmdPos := 0, fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }
  let result ← EIO.toIO' <| (cmd ctx).run (Elab.Command.mkState env {} opts)
  let (_, st) ← match result with
    | .ok v => pure v
    | .error e =>
      let msg ← e.toMessageData.toString
      if e.isRuntime || e.isInterrupt then throw <| IO.Error.resourceExhausted none 0 msg
      if e matches .internal .. then throw <| IO.Error.otherError 0 msg
      throw <| IO.userError msg
  if st.messages.hasErrors then
    let messages := st.messages.toList
    let detail := String.intercalate "\n" (← messages.mapM (·.toString))
    if ← messages.anyM (fun m => if m.severity == .error then isResourceMessage m.data else pure false) then
      throw <| IO.Error.resourceExhausted none 0 detail
    throw <| IO.userError detail
  return st

/-- Elaborate one term, then check the portable proposition in the original foundation. -/
unsafe def prepareGoal (env : Environment) (text : String) (limits : GoalLimits := {})
    (fileName : String := "<expected goal>") (startLine : Nat := 1) (startCol : Nat := 0) : IO Goal := do
  let padded := if startLine ≤ 1 && startCol == 0 then text
    else String.ofList (List.replicate (startLine - 1) '\n' ++ List.replicate startCol ' ') ++ text
  let input := Parser.mkInputContext padded fileName
  let term ← IO.ofExcept (Parser.runParserCategory env `term padded input.fileName)
  let name := unusedName env.toKernelEnv `Leck.expectedGoal
  let mut opts := ({} : Options).setBool `autoImplicit false |>.setBool `Elab.async false
  if let some n := limits.maxHeartbeats then opts := Lean.maxHeartbeats.set opts n
  if let some n := limits.maxRecDepth then opts := Lean.maxRecDepth.set opts n
  let st ← elaborateHeader env input term name opts
  let some declaration := st.env.toKernelEnv.find? name
    | throw <| IO.userError "missing elaborated goal"
  let .thmInfo {type := .forallE _ type (.const ``True []) _, ..} := declaration
    | throw <| IO.userError "unexpected goal declaration"
  -- Elaborators can introduce auxiliary declarations. A portable goal must type-check
  -- using only its original foundation, independent of temporary elaborator state.
  let proposition := (expandGoalAuxiliaries env.toKernelEnv st.env true type).run' {}
  let check := Declaration.defnDecl {
    name, levelParams := declaration.levelParams, type := mkSort .zero, value := proposition
    hints := .abbrev, safety := .safe }
  match env.toKernelEnv.addDeclCore 0 0 check (cancelTk? := none) with
  | .ok checked =>
    let (axs, _) ← IO.ofExcept (auditDeclaration checked name)
    let refs ← (proposition.getUsedConstants.qsort Name.lt).mapM fun n => do
      let some i := env.getModuleIdxFor? n | throw <| IO.userError s!"goal reference outside the foundation: {n}"
      return (n, env.header.moduleNames[i.toNat]!)
    return ⟨declaration.levelParams, proposition, refs, axs⟩
  | .error e =>
    let msg ← (e.toMessageData {}).toString
    match e with
    | .deterministicTimeout | .excessiveMemory | .deepRecursion | .interrupted =>
      throw <| IO.Error.resourceExhausted none 0 msg
    | _ => throw <| IO.userError msg

private def sortLevel? (leanEnv : Environment) (lctx : LocalContext) (ty : Expr) : Option Level :=
  match Kernel.check leanEnv lctx ty with
  | .ok sort =>
    match Kernel.whnf leanEnv lctx sort with
    | .ok (.sort u) => some u
    | _ => none
  | .error _ => none

private def isDefEqOk (leanEnv : Environment) (lctx : LocalContext) (a b : Expr) : Bool :=
  match Kernel.isDefEq leanEnv lctx a b with
  | .ok true => true
  | _ => false

/-- Turn a multi-argument beta-redex `(fun x₁ ... xₖ => body) a₁ ... aₖ` (such as mutual `let rec`)
    into nested single-argument beta-redexes `(fun x₁ => ... (fun xₖ => body) aₖ ... ) a₁`
    when the later domains do not depend on earlier binders. -/
private def curryRedex? (e : Expr) : Option Expr := do
  let fn := e.getAppFn
  let args := e.getAppArgs
  if args.size < 2 || !fn.isLambda then none
  let mut cur := fn
  let mut binders : Array (Name × Expr × BinderInfo) := #[]
  for i in [:args.size] do
    let .lam n d b bi := cur | none
    if i > 0 && d.hasLooseBVars then none
    binders := binders.push (n, d, bi)
    cur := b
  let mut res := cur
  for idx in [:args.size] do
    let i := args.size - 1 - idx
    let (n, d, bi) := binders[i]!
    let arg := args[i]!.liftLooseBVars 0 i
    res := .app (.lam n d res bi) arg
  return res

/-- Build a kernel-checkable transport term `proof : actual` → `expected` that rewrites mismatched
    beta-redex arguments (notably lifted `let rec` auxiliaries vs. their expanded portable bodies)
    using `@Eq.ndrec` + `@Eq.refl` at function type, avoiding beta-reducing a recursive function
    onto large constants inside the kernel. Returns `none` when no redex rewrite applies. -/
private partial def buildTransport? (leanEnv : Environment) (lctx : LocalContext)
    (actual expected proof : Expr) : StateM Nat (Option Expr) := do
  if let (some a', some e') := (curryRedex? actual, curryRedex? expected) then
    return ← buildTransport? leanEnv lctx a' e' proof
  let freshFVar : StateM Nat FVarId := do
    let n ← get
    set (n + 1)
    return ⟨Name.mkNum `_leck_w n⟩
  match actual, expected with
  | .app (.lam _ d₁ b₁ _) arg₁, .app (.lam n₂ d₂ b₂ bi₂) arg₂ =>
    let needRewrite := arg₁ != arg₂ && (b₁.hasLooseBVar 0 || b₂.hasLooseBVar 0)
    if needRewrite && !(isDefEqOk leanEnv lctx d₁ d₂ && isDefEqOk leanEnv lctx arg₁ arg₂) then
      return none
    let xId ← freshFVar
    let x := Expr.fvar xId
    let lctx' := lctx.mkLocalDecl xId n₂ d₂ bi₂
    let hId ← freshFVar
    let hx := Expr.fvar hId
    let b₁x := b₁.instantiate1 x
    let b₂x := b₂.instantiate1 x
    let lctx'' := lctx'.mkLocalDecl hId `_h b₁x
    let inner? ← buildTransport? leanEnv lctx'' b₁x b₂x hx
    if !needRewrite && inner?.isNone then
      return none
    let step1 := match inner? with
      | some inner =>
        mkApp2 (Expr.lam n₂ d₂ (Expr.lam `_h b₁ (inner.abstract #[x, hx]) .default) bi₂) arg₁ proof
      | none => proof
    if !needRewrite then
      return some step1
    let some u := sortLevel? leanEnv lctx d₂ | return none
    let motive := Expr.lam n₂ d₂ b₂ bi₂
    let refl := mkApp2 (mkConst ``Eq.refl [u]) d₂ arg₁
    return some (mkAppN (mkConst ``Eq.ndrec [Level.zero, u]) #[d₂, arg₁, motive, step1, arg₂, refl])
  | .letE _ t₁ v₁ b₁ _, .letE n₂ t₂ v₂ b₂ nd₂ =>
    if v₁ == v₂ then
      let xId ← freshFVar
      let x := Expr.fvar xId
      let lctx' := lctx.mkLetDecl xId n₂ t₂ v₂ nd₂
      let some inner ← buildTransport? leanEnv lctx' (b₁.instantiate1 x) (b₂.instantiate1 x) proof
        | return none
      return some (Expr.letE n₂ t₂ v₂ (inner.abstract #[x]) nd₂)
    else
      let motive := Expr.lam n₂ t₂ b₂ .default
      match Kernel.check leanEnv lctx motive with
      | .error _ => return none
      | .ok _ =>
        buildTransport? leanEnv lctx
          (.app (.lam n₂ t₁ b₁ .default) v₁)
          (.app motive v₂)
          proof
  | .forallE _ _ b₁ _, .forallE n₂ d₂ b₂ bi₂ =>
    let xId ← freshFVar
    let x := Expr.fvar xId
    let lctx' := lctx.mkLocalDecl xId n₂ d₂ bi₂
    let some inner ← buildTransport? leanEnv lctx' (b₁.instantiate1 x) (b₂.instantiate1 x) (mkApp proof x)
      | return none
    return some (Expr.lam n₂ d₂ (inner.abstract #[x]) bi₂)
  | .app (.const ``Not []) a₁, .app (.const ``Not []) a₂ =>
    let hId ← freshFVar
    let h := Expr.fvar hId
    let lctx' := lctx.mkLocalDecl hId `_h a₂
    let some ha₁ ← buildTransport? leanEnv lctx' a₂ a₁ h | return none
    return some (Expr.lam `_h a₂ ((mkApp proof ha₁).abstract #[h]) .default)
  | .app (.app (.const ``And []) a₁) b₁, .app (.app (.const ``And []) a₂) b₂ =>
    let pL := mkApp3 (mkConst ``And.left) a₁ b₁ proof
    let pR := mkApp3 (mkConst ``And.right) a₁ b₁ proof
    let l? ← buildTransport? leanEnv lctx a₁ a₂ pL
    let r? ← buildTransport? leanEnv lctx b₁ b₂ pR
    if l?.isNone && r?.isNone then return none
    return some (mkApp4 (mkConst ``And.intro) a₂ b₂ (l?.getD pL) (r?.getD pR))
  | _, _ => return none

private def checkWitness (env : Kernel.Environment) (thm : TheoremVal) (goal : Goal)
    (order : List Name) : Except Kernel.Exception Bool := do
  let levels := thm.levelParams.map mkLevelParam
  let expected := goal.type.instantiateLevelParams order levels
  let directProof := mkConst thm.name levels
  let leanEnv := Lean.Environment.ofKernelEnv env
  if let some transported := (buildTransport? leanEnv {} thm.type expected directProof).run' 0 then
    let witness := Declaration.thmDecl {
      name := unusedName env `Leck.witness, levelParams := thm.levelParams,
      type := expected, value := transported }
    match env.addDeclCore 0 0 witness (cancelTk? := none) with
    | .ok _ => return true
    | .error (.declTypeMismatch ..) | .error (.appTypeMismatch ..) => return false
    | .error e => throw e
  let witness := Declaration.thmDecl {
    name := unusedName env `Leck.witness, levelParams := thm.levelParams,
    type := expected, value := directProof }
  match env.addDeclCore 0 0 witness (cancelTk? := none) with
  | .ok _ => return true
  | .error (.declTypeMismatch ..) => return false
  | .error e => throw e

private def occurrenceOrder (type : Expr) (params : List Name) : List Name :=
  let used := (collectLevelParams {} type).params.toList
  used ++ params.filter (!used.contains ·)

/-- Return the frozen proposition with its universe binders aligned to the theorem.
    Every successful alignment has an independent, fully polymorphic kernel witness. -/
def matchGoal? (env : Kernel.Environment) (thm : TheoremVal) (goal : Goal) :
    Except Kernel.Exception (Option Goal) := do
  let params := thm.levelParams
  if goal.levels.length != params.length then return none
  if ← checkWitness env thm goal goal.levels then return some goal
  if params.length < 2 then return none
  let pairs := (occurrenceOrder thm.type params).zip (occurrenceOrder goal.type goal.levels)
  let preferred := (params.mapM fun n => pairs.lookup n).getD goal.levels
  if preferred != goal.levels && (← checkWitness env thm goal preferred) then
    return some {goal with levels := preferred}
  -- A valid renaming is still definitionally equal after setting unassigned levels to zero.
  -- This prunes impossible prefixes even when unfolding changes first-occurrence order.
  let leanEnv := Lean.Environment.ofKernelEnv env
  let zeros := List.replicate params.length Level.zero
  unless ← Kernel.isDefEq leanEnv {} (thm.type.instantiateLevelParams params zeros)
      (goal.type.instantiateLevelParams goal.levels zeros) do return none
  let rec search (pending available assigned : List Name) :
      StateT Nat (Except Kernel.Exception) (Option Goal) := do
    match pending, available with
    | _, [last] =>
      let order := (last :: assigned).reverse
      if order == goal.levels || order == preferred then return none
      if ← checkWitness env thm goal order then return some {goal with levels := order}
      return none
    | _ :: rest, _ =>
      for n in available do
        let left+1 ← get | throw (.other "universe parameter matching exceeded its search budget")
        set left
        let others := available.erase n
        let chosen := n :: assigned
        let zeros := List.replicate rest.length Level.zero
        let a := thm.type.instantiateLevelParams params (chosen.reverse.map mkLevelParam ++ zeros)
        let b := goal.type.instantiateLevelParams others zeros
        if ← Kernel.isDefEq leanEnv {} a b then
          if let some hit ← search rest others chosen then return some hit
      return none
    | [], _ => return none
  -- Ambiguous searches are bounded. Exhaustion propagates as an incomplete query.
  (search params preferred []).run' 256

def matchesGoal (env : Kernel.Environment) (thm : TheoremVal) (goal : Goal) :
    Except Kernel.Exception Bool :=
  (matchGoal? env thm goal).map Option.isSome

/-- The controller supplies privately snapshotted, already verified files for the specification
    and its ordered dependency closure. The importer's public view defines the goal's scope. -/
structure GoalContext where
  root : String := ""
  roots : Option (Array String) := none
  modules : Array (String × Array FilePath)
  deriving FromJson

/-- In Lean 4.36 a private import visits all imports, in depth-first postorder.
    Only seed an exact initial segment. Stop at the first completed project
    module or unfamiliar import. An equal set in another order is insufficient:
    declarations with the same name may be selected in a different order. -/
private unsafe def hasImportPrefix (ctx : GoalContext) (root : Name) (base : Environment) :
    IO Bool := do
  if base.header.moduleNames.isEmpty then return false
  let mut files : NameMap FilePath := {}
  for (name, parts) in ctx.modules do
    let n := name.toName
    if parts.size != 1 || (base.getModuleIdx? n).isSome || files.contains n then return false
    files := files.insert n parts[0]!
  let mut pending := #[(root, false)]
  let mut seen : NameSet := {}
  let mut position := 0
  while !pending.isEmpty do
    let (n, closing) := pending.back!
    pending := pending.pop
    if let some path := files.find? n then
      if closing || seen.contains n then return false
      seen := seen.insert n
      let some imports ← plainImportNames? path | return false
      pending := pending.push (n, true)
      for imp in imports.reverse do pending := pending.push (imp, false)
    else
      let some idx := base.getModuleIdx? n | return false
      if idx.toNat < position then continue
      if closing then
        if idx.toNat != position then return false
        position := position + 1
        if position == base.header.moduleNames.size then return true
      else
        pending := pending.push (n, true)
        for imp in base.header.moduleData[idx.toNat]!.imports.reverse do
          pending := pending.push (imp.module, false)
  return false

private unsafe def importContext (ctx : GoalContext) (extensions : Bool)
    (prefixState : Option ImportState := none) : IO Environment := do
  let arts := ctx.modules.foldl (fun m (n, parts) => m.insert n.toName (.ofArrays #[parts])) ({} : NameMap ImportArtifacts)
  let rootNames := match ctx.roots with
    | some rs => if rs.isEmpty then #[ctx.root] else rs
    | none => #[ctx.root]
  if rootNames.isEmpty || rootNames.any (·.isEmpty) then
    throw <| IO.userError "missing specification root"
  if ctx.modules.isEmpty then throw <| IO.userError "missing specification artifacts"
  -- A split dependency does not make its ordinary importer a Lean module.
  -- Keep exported visibility for module-only roots, including mixed closures.
  let anySplit := ctx.modules.any fun (_, ps) => ps.size > 1
  let mut level : OLeanLevel := if anySplit then .exported else .private
  if anySplit then
    for root in rootNames do
      if let some (_, #[file]) := ctx.modules.find? (fun (n, _) => n == root) then
        if (← plainImportNames? file).isSome then
          level := .private
          break
  let imports : Array Import := rootNames.map fun r => {module := r.toName}
  if let some raw := prefixState then
    if extensions || level != .private || imports.any (·.module.isAnonymous) then
      throw <| IO.userError "invalid private specification import"
    return ← withImporting do
      let (_, extended) ← (importModulesCore imports level arts).run raw
      finalizeImport extended imports {} 0 (leakEnv := false) (loadExts := false) (level := level)
  importModules imports {} (loadExts := extensions) (level := level) (arts := arts)

/-- A theorem must see the same meanings the issuer used, including definitions underneath a
    direct reference. Compare the kernel declarations, never their pretty-printed names. -/
private partial def firstDifference (spec actual : Kernel.Environment) (todo : List Name)
    (seen : NameSet := {}) : Option Name := Id.run do
  let n :: rest := todo | return none
  if seen.contains n then return firstDifference spec actual rest seen
  let some original := spec.find? n | return some n
  if actual.find? n != some original then return some n
  return firstDifference spec actual (original.getUsedConstantsAsSet.toList ++ rest) (seen.insert n)

/-- Apply a foundation constant to the issued expression without invoking the elaborator.
    The kernel witness will check the resulting proposition in the theorem's environment. -/
def applyGoalOperator (foundation : Environment) (actual : Kernel.Environment)
    (goal : Goal) (operator : String) : Except String Goal := do
  let n := operator.toName
  let some idx := foundation.getModuleIdxFor? n | throw s!"unknown foundation operator: {operator}"
  let some decl := foundation.toKernelEnv.find? n | throw s!"missing foundation operator: {operator}"
  unless !n.isAnonymous && n.toString == operator && decl.levelParams.isEmpty &&
      !decl.isUnsafe && !decl.isPartial && (decl.type matches .forallE _ (.sort .zero) (.sort .zero) _) do
    throw s!"expected a monomorphic foundation constant of type Prop → Prop: {operator}"
  if let some different := firstDifference foundation.toKernelEnv actual [n] then
    throw s!"different or hidden operator declaration: {different}"
  let (axs, _) ← auditDeclaration foundation.toKernelEnv n
  let refs := if goal.references.any (·.1 == n) then goal.references
    else (goal.references.push (n, foundation.header.moduleNames[idx.toNat]!)).qsort (fun a b => Name.lt a.1 b.1)
  return { goal with
    type := mkApp (mkConst n) goal.type
    references := refs
    axioms := (goal.axioms ++ axs).toList.eraseDups.toArray.qsort Name.lt }

unsafe def checkGoalContext (ctx : GoalContext) (goal : Goal) (actual : Kernel.Environment)
    (resident : Option (Environment × ImportState) := none) : IO (Option String) := do
  let mut seed := none
  let mut borrowed : Std.HashSet FilePath := {}
  if let some (base, raw) := resident then
    let first := ((ctx.roots.getD #[])[0]?.getD ctx.root).toName
    if ← hasImportPrefix ctx first base then
      for r in base.header.regions do borrowed := borrowed.insert r.filePath
      unless ctx.modules.any (fun (_, ps) => ps.any borrowed.contains) do
        seed := some raw
  if (← IO.getEnv "LECK_TRACE_QUERY") == some "1" then
    IO.eprintln s!"leck: specification import prefix shared={seed.isSome}"
  let spec ← importContext ctx false seed
  try
    -- The mismatching name can come from a transitive declaration mapped in spec's regions.
    -- Render the complete diagnostic while that environment is still alive.
    return (firstDifference spec.toKernelEnv actual (goal.references.map (·.1)).toList).map
      fun n => s!"different or hidden specification declaration: {n}"
  finally
    -- Lean collects .olean and IR parts separately. The borrowed mappings
    -- are not a single contiguous slice of the finalized environment.
    if seed.isNone then freeImportedEnvironment spec
    else freeRequestRegions (spec.header.regions.filter fun r => !borrowed.contains r.filePath)

structure GoalRequest where
  sysroot : FilePath
  basePath : Array FilePath
  foundation : Array String
  context : Option GoalContext := none
  text : String
  output : FilePath
  limits : GoalLimits := {}
  deriving FromJson

structure FoundationGoal where
  text : String
  output : FilePath
  limits : GoalLimits := {}
  deriving FromJson

unsafe def goalEnvironment (foundation : Array String) (loadExts : Bool := true) : IO Environment := do
  let roots := if foundation.isEmpty then #["Init"] else foundation
  importModules (roots.map fun n => {module := n.toName}) {} (loadExts := loadExts)

unsafe def saveGoal (env : Environment) (r : FoundationGoal) : IO Unit := do
  let goal ← prepareGoal env r.text r.limits
  discard <| CompactedRegion.save r.output `Leck.goal goal #[] none

unsafe def writeGoal (r : GoalRequest) : IO Unit := do
  searchPathRef.set (libDir r.sysroot :: r.basePath.toList)
  enableInitializersExecution
  let env ← match r.context with
    | some ctx => importContext ctx true
    | none => goalEnvironment r.foundation
  saveGoal env ⟨r.text, r.output, r.limits⟩

structure ParseHeaderRequest where
  fileName : String := "<goal>"
  text : String
  deriving FromJson

/-- Parse a standalone goal file using Lean's actual module header grammar (comments,
    multi-line headers, ordered imports) and split off the trailing proposition text. -/
def parseGoalHeader (req : ParseHeaderRequest) : IO Json := do
  let inputCtx := Parser.mkInputContext req.text req.fileName
  let (headerStx, mps, messages) ← Parser.parseHeader inputCtx
  if messages.hasErrors then
    let detail := String.intercalate "\n" (← messages.toList.mapM (·.toString))
    return Json.mkObj [("state", toJson "goalError"), ("reason", toJson detail)]
  let mut imports : Array String := #[]
  if let `(Parser.Module.header| $[module%$moduleTk?]? $[prelude%$preludeTk?]? $importsStx*) := headerStx then
    if let some tk := moduleTk? then
      let pos := inputCtx.fileMap.toPosition (tk.getPos?.getD 0)
      return Json.mkObj [("state", toJson "goalError"),
        ("reason", toJson s!"{req.fileName}:{pos.line}:{pos.column}: error: standalone goal files do not support the `module` header keyword")]
    if let some tk := preludeTk? then
      let pos := inputCtx.fileMap.toPosition (tk.getPos?.getD 0)
      return Json.mkObj [("state", toJson "goalError"),
        ("reason", toJson s!"{req.fileName}:{pos.line}:{pos.column}: error: standalone goal files do not support `prelude`")]
    for stx in importsStx do
      if let `(Parser.Module.import| $[public]? $[meta]? import $[all]? $mod) := stx then
        imports := imports.push mod.getId.toString
  let (body, startLine, startCol) :=
    if imports.isEmpty then
      (req.text, 1, 0)
    else
      let p := inputCtx.fileMap.toPosition mps.pos
      -- Lean normalizes CRLF before parsing. Map the position back before
      -- slicing the original UTF-8 bytes used for the statement digest.
      let start := if inputCtx.endPos == req.text.rawEndPos then mps.pos
        else (FileMap.ofString req.text).ofPosition p
      let body := start.extract req.text req.text.rawEndPos
      (body, p.line, p.column)
  if body.trimAscii.isEmpty then
    let eofPos := inputCtx.fileMap.toPosition inputCtx.endPos
    let msg := if imports.isEmpty then
      s!"{req.fileName}:{eofPos.line}:{eofPos.column}: error: expected a Lean proposition"
    else
      s!"{req.fileName}:{eofPos.line}:{eofPos.column}: error: expected a Lean proposition after import header"
    return Json.mkObj [("state", toJson "goalError"), ("reason", toJson msg)]
  return Json.mkObj [
    ("state", toJson "parsed"),
    ("imports", toJson imports),
    ("body", toJson body),
    ("startLine", toJson startLine),
    ("startCol", toJson startCol)]

private structure GoalEnvSnap where
  env : Environment
  initModIdxs : Array Nat

private def regionsToModuleArtifacts (regions : Array CompactedRegion) : Array ModuleArtifacts :=
  Id.run do
    let mut order : Array String := #[]
    let mut byBase : Std.HashMap String ModuleArtifacts := {}
    for region in regions do
      let p := region.filePath
      let (base, upd) : String × (ModuleArtifacts → ModuleArtifacts) :=
        match p.extension with
        | some "server"  => (p.withExtension "" |>.toString, fun a => { a with oleanServer? := p })
        | some "private" => (p.withExtension "" |>.toString, fun a => { a with oleanPrivate? := p })
        | some "ir"      => (p.withExtension "olean" |>.toString, fun a => { a with ir? := p })
        | some "sig"     => (p.withExtension "" |>.withExtension "olean" |>.toString, fun a => { a with irSig? := p })
        | _              => (p.toString, fun a => { a with olean? := p })
      unless byBase.contains base do
        order := order.push base
      byBase := byBase.insert base (upd (byBase.getD base {}))
    return order.map (byBase[·]!)

private unsafe def readModuleArtifactRegions (arts : ModuleArtifacts) :
    IO (Array CompactedRegion) := do
  let mut oleanRegions : Array CompactedRegion := #[]
  for partPath in arts.oleanParts do
    let (_, region) ← CompactedRegion.read (α := ModuleData) partPath oleanRegions
    oleanRegions := oleanRegions.push region
  let mut irRegions : Array CompactedRegion := #[]
  for partPath in arts.irParts do
    let (_, region) ← CompactedRegion.read (α := ModuleData) partPath irRegions
    irRegions := irRegions.push region
  return oleanRegions ++ irRegions

private unsafe def loadGoalEnvSnap (fname depsFile : FilePath) : IO Environment := do
  let moduleArts : Array ModuleArtifacts ←
    match Json.parse (← IO.FS.readFile depsFile) >>= fromJson? with
    | .ok arts => pure arts
    | .error e => throw <| IO.userError s!"invalid snapshot deps file: {e}"
  let defaultNumWorkers := min (System.Platform.Internal.getHardwareConcurrency ()).toNat 4
  let numWorkers := max 1 <|
    ((← IO.getEnv "LEAN_IMPORT_WORKERS").bind (·.toNat?)).getD defaultNumWorkers
  let mut chunkTasks := Array.emptyWithCapacity numWorkers
  for w in 0...numWorkers do
    chunkTasks := chunkTasks.push (← IO.asTask (do
      let mut regions : Array CompactedRegion := #[]
      let mut i := w
      while i < moduleArts.size do
        regions := regions ++ (← readModuleArtifactRegions moduleArts[i]!)
        i := i + numWorkers
      return regions))
  let mut depRegions : Array CompactedRegion := Array.emptyWithCapacity (moduleArts.size * 4)
  for t in chunkTasks do
    depRegions := depRegions ++ (← IO.ofExcept t.get)
  let (snap, _region) ← CompactedRegion.read (α := GoalEnvSnap) fname depRegions
  enableInitializersExecution
  withImporting do
    Lean.runInitAttrsForModules snap.env snap.initModIdxs {}
  enableInitializersExecution
  return snap.env

structure GoalEnvWarmRequest where
  sysroot : FilePath
  searchPath : Array FilePath := #[]
  imports : Array String
  output : FilePath
  depsOutput : FilePath
  deriving FromJson

unsafe def warmGoalEnv (r : GoalEnvWarmRequest) : IO Json := do
  let t0 ← IO.monoMsNow
  searchPathRef.set (libDir r.sysroot :: r.searchPath.toList)
  enableInitializersExecution
  let roots := if r.imports.isEmpty then #["Init"] else r.imports
  let env ← importModules (roots.map fun n => {module := n.toName}) {} (loadExts := true) (leakEnv := true)
  let t1 ← IO.monoMsNow
  let toSave : GoalEnvSnap := { env, initModIdxs := getRegularInitAttrModIdxs env }
  let compactor ← CompactedRegion.save r.output `Leck.goalEnv toSave env.header.regions none (allowClosures := true)
  let moduleArts := regionsToModuleArtifacts env.header.regions
  IO.FS.writeFile r.depsOutput (toJson moduleArts).compress
  Runtime.forget compactor
  let t2 ← IO.monoMsNow
  return Json.mkObj [
    ("state", toJson "warmed"),
    ("importMs", toJson (t1 - t0)),
    ("saveMs", toJson (t2 - t1)),
    ("regions", toJson env.header.regions.size),
    ("modules", toJson moduleArts.size)]

structure GoalIssueRequest where
  sysroot : FilePath
  searchPath : Array FilePath := #[]
  basePath : Array FilePath := #[]
  imports : Array String := #[]
  text : String
  output : FilePath
  fileName : String := "<expected goal>"
  startLine : Nat := 1
  startCol : Nat := 0
  limits : GoalLimits := {}
  envSnapshot : Option FilePath := none
  envSnapshotDeps : Option FilePath := none
  deriving FromJson

unsafe def issueGoal (r : GoalIssueRequest) : IO Json := do
  let t0 ← IO.monoMsNow
  searchPathRef.set (libDir r.sysroot :: (r.searchPath ++ r.basePath).toList)
  let loadFull : IO (Except String Environment) := do
    try
      enableInitializersExecution
      let roots := if r.imports.isEmpty then #["Init"] else r.imports
      let env ← importModules (roots.map fun n => {module := n.toName}) {} (loadExts := true) (leakEnv := true)
      return .ok env
    catch e => return .error e.toString
  let (envRes, envHit, envFallback) ← match r.envSnapshot, r.envSnapshotDeps with
    | some snapPath, some depsPath =>
      try
        let env ← loadGoalEnvSnap snapPath depsPath
        pure (Except.ok env, true, none)
      catch e =>
        let fallbackMsg := e.toString
        pure (← loadFull, false, some fallbackMsg)
    | _, _ => pure (← loadFull, false, none)
  let t1 ← IO.monoMsNow
  let env ← match envRes with
    | .ok env => pure env
    | .error msg =>
      return Json.mkObj ([
        ("state", toJson "incomplete"),
        ("code", toJson "import_error"),
        ("reason", toJson msg),
        ("envSnapshotHit", toJson envHit),
        ("loadMs", toJson (t1 - t0))
      ] ++ (envFallback.map fun f => [("envSnapshotFallback", toJson f)]).getD [])
  let parsed : Except IO.Error Goal ←
    try pure (.ok (← prepareGoal env r.text r.limits r.fileName r.startLine r.startCol))
    catch e => pure (.error e)
  let t2 ← IO.monoMsNow
  match parsed with
  | .error e =>
    let (state, code, msg) := match e with
      | .resourceExhausted _ _ m => ("incomplete", "resource_exhausted", m)
      | .userError m =>
        if resourceDiagnostic m then ("incomplete", "resource_exhausted", m)
        else ("goalError", "goal_error", m)
      | _ => ("incomplete", "worker_error", e.toString)
    return Json.mkObj ([
      ("state", toJson state),
      ("code", toJson code),
      ("reason", toJson msg),
      ("envSnapshotHit", toJson envHit),
      ("loadMs", toJson (t1 - t0)),
      ("elabMs", toJson (t2 - t1))
    ] ++ (envFallback.map fun f => [("envSnapshotFallback", toJson f)]).getD [])
  | .ok value =>
    discard <| CompactedRegion.save r.output `Leck.goal value #[] none
    let t3 ← IO.monoMsNow
    return Json.mkObj ([
      ("state", toJson "issued"),
      ("code", toJson "issued"),
      ("envSnapshotHit", toJson envHit),
      ("loadMs", toJson (t1 - t0)),
      ("elabMs", toJson (t2 - t1)),
      ("saveMs", toJson (t3 - t2)),
      ("levels", toJson (value.levels.map Name.toString)),
      ("references", toJson value.references),
      ("axioms", toJson (value.axioms.map Name.toString))
    ] ++ (envFallback.map fun f => [("envSnapshotFallback", toJson f)]).getD [])

end Leck
