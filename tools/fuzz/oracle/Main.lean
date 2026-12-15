import Lean.Replay
import Lean.Data.Json
import LeanExport.Parse

open Lean

private def readExact (stream : IO.FS.Stream) (n : Nat) : IO ByteArray := do
  let mut out := ByteArray.emptyWithCapacity n
  while out.size < n do
    let rem := n - out.size
    let chunkSize := min rem 65536
    let chunk ← stream.read (USize.ofNat chunkSize)
    if chunk.isEmpty then
      throw <| IO.userError s!"unexpected EOF after {out.size} of {n} bytes"
    out := out ++ chunk
  return out

private def checkSafeOnly (origConstMap : Std.HashMap Name ConstantInfo) : IO Unit := do
  for (n, ci) in origConstMap.toList do
    match ci with
    | .axiomInfo v =>
      if v.isUnsafe then throw <| IO.userError s!"unsafe axiom {n}"
    | .defnInfo v =>
      if v.safety != .safe then throw <| IO.userError s!"unsafe/partial def {n}"
    | .opaqueInfo v =>
      if v.isUnsafe then throw <| IO.userError s!"unsafe opaque {n}"
    | .inductInfo v =>
      if v.isUnsafe then throw <| IO.userError s!"unsafe inductive {n}"
    | .ctorInfo v =>
      if v.isUnsafe then throw <| IO.userError s!"unsafe ctor {n}"
    | .recInfo v =>
      if v.isUnsafe then throw <| IO.userError s!"unsafe rec {n}"
    | _ => pure ()

private def rulesMatch (a b : List RecursorRule) : Bool :=
  a.length == b.length &&
  (a.zip b).all fun (x, y) =>
    x.ctor == y.ctor && x.nfields == y.nfields && Expr.eqv x.rhs y.rhs

private def checkStructuralMetadata
    (origConstMap : Std.HashMap Name ConstantInfo)
    (kernelEnv : Kernel.Environment) : IO Unit := do
  for (n, info) in origConstMap.toList do
    match info with
    | .quotInfo _ =>
      let some info' := kernelEnv.find? n |
        throw <| IO.userError s!"Could not find quotient constant in final kernel env: {n}"
      if info != info' then
        throw <| IO.userError s!"Quotient constant mismatch on: {n}"
    | .inductInfo v =>
      let some (.inductInfo v') := kernelEnv.find? n |
        throw <| IO.userError s!"Could not find inductive in final kernel env: {n}"
      if v.levelParams != v'.levelParams || v.numParams != v'.numParams ||
         v.numIndices != v'.numIndices || v.all != v'.all || v.ctors != v'.ctors ||
         v.numNested != v'.numNested || v.isRec != v'.isRec ||
         v.isReflexive != v'.isReflexive || v.isUnsafe != v'.isUnsafe ||
         !Expr.eqv v.type v'.type then
        throw <| IO.userError s!"Inductive metadata mismatch on: {n}"
    | .ctorInfo v =>
      let some (.ctorInfo v') := kernelEnv.find? n |
        throw <| IO.userError s!"Could not find ctor in final kernel env: {n}"
      if v.levelParams != v'.levelParams || v.induct != v'.induct ||
         v.cidx != v'.cidx || v.numParams != v'.numParams ||
         v.numFields != v'.numFields || v.isUnsafe != v'.isUnsafe ||
         !Expr.eqv v.type v'.type then
        throw <| IO.userError s!"Ctor metadata mismatch on: {n}"
    | .recInfo v =>
      let some (.recInfo v') := kernelEnv.find? n |
        throw <| IO.userError s!"Could not find recursor in final kernel env: {n}"
      if v.levelParams != v'.levelParams || v.all != v'.all ||
         v.numParams != v'.numParams || v.numIndices != v'.numIndices ||
         v.numMotives != v'.numMotives || v.numMinors != v'.numMinors ||
         v.k != v'.k || v.isUnsafe != v'.isUnsafe ||
         !Expr.eqv v.type v'.type || !rulesMatch v.rules v'.rules then
        throw <| IO.userError s!"Recursor metadata mismatch on: {n}"
    | _ => pure ()

private def normLevel : Level → Level
  | .zero => .zero
  | .param n => .param n
  | .mvar id => .mvar id
  | .succ u => (Level.succ (normLevel u)).normalize
  | .max a b => (Level.max (normLevel a) (normLevel b)).normalize
  | .imax a b => (Level.imax (normLevel a) (normLevel b)).normalize

private def normExpr : Expr → Expr
  | .sort u => .sort (normLevel u)
  | .const n us => .const n (us.map normLevel)
  | .app f a => .app (normExpr f) (normExpr a)
  | .lam n d b bi => .lam n (normExpr d) (normExpr b) bi
  | .forallE n d b bi => .forallE n (normExpr d) (normExpr b) bi
  | .letE n t v b nd => .letE n (normExpr t) (normExpr v) (normExpr b) nd
  | .mdata d e => .mdata d (normExpr e)
  | .proj n i s => .proj n i (normExpr s)
  | e => e

private def normConstInfo : ConstantInfo → ConstantInfo
  | .axiomInfo v => .axiomInfo { v with type := normExpr v.type }
  | .defnInfo v => .defnInfo { v with type := normExpr v.type, value := normExpr v.value }
  | .thmInfo v => .thmInfo { v with type := normExpr v.type, value := normExpr v.value }
  | .opaqueInfo v => .opaqueInfo { v with type := normExpr v.type, value := normExpr v.value }
  | .quotInfo v => .quotInfo { v with type := normExpr v.type }
  | .inductInfo v => .inductInfo { v with type := normExpr v.type }
  | .ctorInfo v => .ctorInfo { v with type := normExpr v.type }
  | .recInfo v =>
    .recInfo {
      v with
      type := normExpr v.type
      rules := v.rules.map fun r => { r with rhs := normExpr r.rhs }
    }

private def checkPayload (bytes : ByteArray) (normalizeLevels : Bool) : IO Json := do
  let bufRef ← IO.mkRef ({ data := bytes, pos := 0 } : IO.FS.Stream.Buffer)
  let memStream := IO.FS.Stream.ofBuffer bufRef
  let exportEnv ←
    try
      LeanExport.parseStream memStream
    catch e =>
      return Json.mkObj [
        ("status", Json.str "rejected"),
        ("stage", Json.str "parse"),
        ("error", Json.str (toString e))
      ]
  let origConstMap :=
    if normalizeLevels then
      exportEnv.constMap.fold (init := {}) fun acc k v => acc.insert k (normConstInfo v)
    else
      exportEnv.constMap
  try
    checkSafeOnly origConstMap
  catch e =>
    return Json.mkObj [
      ("status", Json.str "rejected"),
      ("stage", Json.str "safety"),
      ("error", Json.str (toString e))
    ]
  -- Fresh empty kernel environment per case guarantees complete isolation.
  let env ← Lean.mkEmptyEnvironment
  let mut kernelEnv := env.toKernelEnv
  let quotTargets := [`Quot.mk, `Quot.lift, `Quot.ind]
  let kernelConstMap := quotTargets.foldl (init := origConstMap) (·.erase ·)
  try
    kernelEnv ← kernelEnv.replay kernelConstMap
  catch e =>
    return Json.mkObj [
      ("status", Json.str "rejected"),
      ("stage", Json.str "replay"),
      ("error", Json.str (toString e))
    ]
  try
    checkStructuralMetadata origConstMap kernelEnv
    return Json.mkObj [("status", Json.str "accepted")]
  catch e =>
    return Json.mkObj [
      ("status", Json.str "rejected"),
      ("stage", Json.str "postcheck"),
      ("error", Json.str (toString e))
    ]

private def stripCrLf (s : String) : String :=
  let s := if s.endsWith "\n" then (s.dropEnd 1).toString else s
  if s.endsWith "\r" then (s.dropEnd 1).toString else s

def main : IO UInt32 := do
  let stdin ← IO.getStdin
  let stdout ← IO.getStdout
  while true do
    let rawLine ← stdin.getLine
    if rawLine.isEmpty then
      break
    let line := stripCrLf rawLine
    if line == "QUIT" then
      break
    else if line == "PING" then
      stdout.putStrLn (Json.mkObj [("status", Json.str "pong")]).compress
      stdout.flush
    else if line.startsWith "CASE " || line.startsWith "CASE_NORM " then
      let normalizeLevels := line.startsWith "CASE_NORM "
      let prefixLen := if normalizeLevels then 10 else 5
      let lenStr := (line.drop prefixLen).toString
      let some len := lenStr.toNat? | do
        stdout.putStrLn (Json.mkObj [
          ("status", Json.str "protocol_error"),
          ("error", Json.str s!"invalid length: {lenStr}")
        ]).compress
        stdout.flush
        return 2
      let bytes ← readExact stdin len
      let resp ← checkPayload bytes normalizeLevels
      stdout.putStrLn resp.compress
      stdout.flush
    else if line.isEmpty then
      continue
    else
      stdout.putStrLn (Json.mkObj [
        ("status", Json.str "protocol_error"),
        ("error", Json.str s!"unknown command: {line}")
      ]).compress
      stdout.flush
      return 2
  return 0
