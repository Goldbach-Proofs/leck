import Leck.Inputs
import Leck.Audit
import Lean.Elab.Frontend

namespace Leck
open Lean System

structure Goal where
  levels : List Name
  type : Expr
  /-- Direct references and their originating foundation modules at issuance. -/
  references : Array (Name × Name)
  axioms : Array Name
  deriving Inhabited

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

/-- Only checked theorem bodies and pattern-matching machinery created while elaborating
    this term can be substituted. In particular an axiom has no body to substitute. -/
private def portableAuxValue? (env : Environment) (c : ConstantInfo) : Option Expr :=
  match c with
  | .thmInfo t => some t.value
  | .defnInfo d =>
    if d.safety == .safe && (Meta.isMatcherCore env d.name || isSparseCasesOn env d.name)
    then some d.value else none
  | _ => none

/-- Cache generic bodies for this issuance only. Instantiate a body at each occurrence's
    universe levels. Imported declarations retain their identity in the frozen expression. -/
private partial def expandGoalAuxiliaries (base : Kernel.Environment) (elaborated : Environment)
    (e : Expr) : StateM (NameMap (List Name × Expr)) Expr := do
  let mut changed := false
  for n in e.getUsedConstants do
    if (base.find? n).isSome then continue
    unless (← get).contains n do
      let some decl := elaborated.toKernelEnv.find? n | continue
      let some value := portableAuxValue? elaborated decl | continue
      let body ← expandGoalAuxiliaries base elaborated value
      modify (·.insert n (decl.levelParams, body))
    changed := true
  if !changed then return e
  let bodies ← get
  return e.replace fun
    | .const n us => do
      let (params, body) ← bodies.find? n
      return body.instantiateLevelParams params us
    | _ => none

/-- Parse one term from the authoritative input and elaborate its syntax tree in the supplied
    foundation. Never execute the input as a sequence of commands. -/
unsafe def prepareGoal (env : Environment) (text : String) : IO Goal := do
  let input := Parser.mkInputContext text "<expected goal>"
  let term ← IO.ofExcept (Parser.runParserCategory env `term text input.fileName)
  let name := unusedName env.toKernelEnv `Leck.expectedGoal
  let cmd : Elab.Command.CommandElabM Unit := do
    let levels := universeNames term
    let id ← if levels.isEmpty then `(declId| $(mkIdent name))
      else `(declId| $(mkIdent name).{$levels,*})
    -- Elaborating in declaration-type position preserves proof arguments in the proposition.
    -- A definition's value can be compiled with hoisted auxiliary proofs.
    let stx ← if env.header.isModule then
      `(command| public axiom $id:declId : $(⟨term⟩):term)
    else `(command| axiom $id:declId : $(⟨term⟩):term)
    Elab.Command.elabCommandTopLevel stx
  let ctx : Elab.Command.Context := {
    cmdPos := 0, fileName := input.fileName, fileMap := input.fileMap, snap? := none, cancelTk? := none }
  let opts := ({} : Options).setBool `autoImplicit false |>.setBool `Elab.async false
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
  let some (.axiomInfo declaration) := st.env.toKernelEnv.find? name
    | throw <| IO.userError "goal did not elaborate to a proposition"
  -- Elaborators can introduce auxiliary declarations. A portable goal must type-check
  -- using only its original foundation, independent of temporary elaborator state.
  let proposition := (expandGoalAuxiliaries env.toKernelEnv st.env declaration.type).run' {}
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

def matchesGoal (env : Kernel.Environment) (thm : TheoremVal) (goal : Goal) :
    Except Kernel.Exception Bool := do
  if goal.levels.length != thm.levelParams.length then return false
  let levels := thm.levelParams.map mkLevelParam
  let expected := goal.type.instantiateLevelParams goal.levels levels
  let witness := Declaration.thmDecl {
    name := unusedName env `Leck.witness, levelParams := thm.levelParams,
    type := expected, value := mkConst thm.name levels }
  match env.addDeclCore 0 0 witness (cancelTk? := none) with
  | .ok _ => return true
  | .error (.declTypeMismatch ..) => return false
  | .error e => throw e

/-- The controller supplies privately snapshotted, already verified files for the specification
    and its ordered dependency closure. The importer's public view defines the goal's scope. -/
structure GoalContext where
  root : String
  modules : Array (String × Array FilePath)
  deriving FromJson

private unsafe def importContext (ctx : GoalContext) (extensions : Bool) : IO Environment := do
  let arts := ctx.modules.foldl (fun m (n, parts) => m.insert n.toName (.ofArrays #[parts])) ({} : NameMap ImportArtifacts)
  let some (_, parts) := ctx.modules.back? | throw <| IO.userError "missing specification artifacts"
  let level : OLeanLevel := if parts.size > 1 then .exported else .private
  importModules #[{module := ctx.root.toName}] {} (loadExts := extensions) (level := level) (arts := arts)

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

unsafe def checkGoalContext (ctx : GoalContext) (goal : Goal) (actual : Kernel.Environment) : IO (Option String) := do
  let spec ← importContext ctx false
  try
    -- The mismatching name can come from a transitive declaration mapped in spec's regions.
    -- Render the complete diagnostic while that environment is still alive.
    return (firstDifference spec.toKernelEnv actual (goal.references.map (·.1)).toList).map
      fun n => s!"different or hidden specification declaration: {n}"
  finally spec.freeRegions

structure GoalRequest where
  sysroot : FilePath
  basePath : Array FilePath
  foundation : Array String
  context : Option GoalContext := none
  text : String
  output : FilePath
  deriving FromJson

structure FoundationGoal where
  text : String
  output : FilePath
  deriving FromJson

unsafe def goalEnvironment (foundation : Array String) (loadExts : Bool := true) : IO Environment := do
  let roots := if foundation.isEmpty then #["Init"] else foundation
  importModules (roots.map fun n => {module := n.toName}) {} (loadExts := loadExts)

unsafe def saveGoal (env : Environment) (r : FoundationGoal) : IO Unit := do
  let goal ← prepareGoal env r.text
  discard <| CompactedRegion.save r.output `Leck.goal goal #[] none

unsafe def writeGoal (r : GoalRequest) : IO Unit := do
  searchPathRef.set (libDir r.sysroot :: r.basePath.toList)
  enableInitializersExecution
  let env ← match r.context with
    | some ctx => importContext ctx true
    | none => goalEnvironment r.foundation
  saveGoal env ⟨r.text, r.output⟩

end Leck
