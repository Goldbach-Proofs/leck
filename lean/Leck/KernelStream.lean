import Lean

/-!
The pinned worker owns the .olean reader. For independent replay it emits
the exact local constants, then just the computational closure of their
already certified imports. There are no paths, module names, trust flags or
serialized Lean pointers in the stream. Local order is reconstructed in Rust.
-/

namespace Leck.KernelStream
open Lean

private structure Encoding where
  names : Std.HashMap Name Nat := {}
  levels : Std.HashMap Level Nat := {}
  -- Serialize the DAG already in memory. Each key holds its Expr alive
  -- until the frame ends. Equal terms from different allocations may get
  -- distinct IDs. Only the traversal IDs cross the wire, never addresses.
  terms : Std.HashMap Lean.Meta.Sym.ExprPtr Nat := {}
  pending : Array Name := #[]
  seen : NameSet := {}
  buffer : ByteArray := .empty
  deferImports : Bool := false
  literals : Array Nat := #[]

private abbrev Emit := StateRefT Encoding IO

@[inline] private def word (b : ByteArray) (x : UInt32) : ByteArray :=
  (((b.push x.toUInt8).push (x >>> 8).toUInt8).push (x >>> 16).toUInt8).push (x >>> 24).toUInt8

@[inline] private def pair (b : ByteArray) (x y : Nat) : ByteArray :=
  word (word b x.toUInt32) y.toUInt32

private def send (payload : ByteArray) : IO Unit := do
  let out ← IO.getStdout
  out.write (word .empty payload.size.toUInt32)
  unless payload.isEmpty do out.write payload

@[inline] private def append (f : ByteArray → ByteArray) : Emit Unit := do
  let full ← modifyGet fun s : Encoding =>
    let b := f s.buffer
    if b.size >= 262144 then (some b, {s with buffer := .empty})
    else (none, {s with buffer := b})
  if let some b := full then send b

@[inline] private def u32 (n : Nat) : Emit Unit := do
  if n >= 2^32 then throw <| IO.userError "worker index exceeds the wire format"
  append fun b => word b n.toUInt32

private def blob (bytes : ByteArray) : Emit Unit := do
  if bytes.size > 128 * 1024 * 1024 then throw <| IO.userError "worker literal limit"
  u32 bytes.size
  -- Keep large payloads in their own block. A zero-length block ends
  -- the whole stream, so only flush a nonempty prefix.
  if bytes.size >= 262144 then
    let pending ← modifyGet fun s : Encoding => (s.buffer, {s with buffer := .empty})
    unless pending.isEmpty do send pending
    send bytes
  else
    append fun b => b ++ bytes

/-- Emit little-endian UInt64 limbs. Split large numbers only down to short
    runs. Shifting a very large number once per limb is quadratic, while
    recursively splitting every word forces many GMP allocations. -/
@[inline] private def word64 (b : ByteArray) (x : UInt64) : ByteArray :=
  word (word b x.toUInt32) (x >>> 32).toUInt32

private def shortLimbs (b : ByteArray) (x count : Nat) : ByteArray := Id.run do
  let mut y := x
  let mut buf := b
  for _ in [:count - 1] do
    buf := word64 buf y.toUInt64
    y := y >>> 64
  return word64 buf y.toUInt64

private partial def limbs (b : ByteArray) (x count : Nat) : ByteArray :=
  if count ≤ 48 then shortLimbs b x count
  else
    let low := count / 2
    let shift := low * 64
    let smaller := x &&& ((1 <<< shift) - 1)
    limbs (limbs b smaller low) (x >>> shift) (count - low)

-- An empty result selects the portable implementation. The byte count is
-- derived independently here and in the native encoder.
@[extern "leck_nat_limbs"]
private opaque nativeLimbs (n : @& Nat) : ByteArray

private def encodeNat (n count : Nat) : ByteArray := Id.run do
  if count >= 64 then
    let bytes := nativeLimbs n
    if bytes.size == count * 8 then return bytes
  return limbs (ByteArray.emptyWithCapacity (count * 8)) n count

private def need (n : Name) : Emit Unit := do
  unless (← get).seen.contains n do
    modify fun s => {s with seen := s.seen.insert n, pending := s.pending.push n}

private partial def nameId (n : Name) : Emit Nat := do
  if n.isAnonymous then return 0
  if let some i := (← get).names[n]? then return i
  match n with
  | .anonymous => return 0
  | .str p s =>
    let i ← nameId p
    append fun b => word (b.push 1) i.toUInt32
    blob s.toUTF8
  | .num p k =>
    if k >= 2^64 then throw <| IO.userError "numeric name component exceeds the wire format"
    let i ← nameId p
    append fun b => pair (word (b.push 2) i.toUInt32) k (k >>> 32)
  let id := (← get).names.size + 1
  modify fun s => {s with names := s.names.insert n id}
  return id

private partial def levelId (u : Level) : Emit Nat := do
  if u == .zero then return 0
  if let some i := (← get).levels[u]? then return i
  match u with
  | .zero => return 0
  | .mvar .. => throw <| IO.userError "unresolved universe metavariable"
  | .param n =>
    let i ← nameId n
    append fun b => word (b.push 3) i.toUInt32
  | .succ v =>
    let i ← levelId v
    append fun b => word (b.push 4) i.toUInt32
  | .max x y | .imax x y =>
    let i ← levelId x
    let j ← levelId y
    append fun b => pair (b.push (if u matches .max .. then 5 else 6)) i j
  let id := (← get).levels.size + 1
  modify fun s => {s with levels := s.levels.insert u id}
  return id

@[inline] private def indices (b : ByteArray) (xs : List Nat) : ByteArray :=
  xs.foldl (fun a i => word a i.toUInt32) (word b xs.length.toUInt32)

private partial def termId (e : Expr) : Emit Nat := do
  if let some i := (← get).terms[Lean.Meta.Sym.ExprPtr.mk e]? then return i
  match e with
  | .mvar .. | .fvar .. => throw <| IO.userError "open term in a compiled declaration"
  | .mdata _ body => return ← termId body
  | .app x y | .forallE _ x y _ | .lam _ x y _ =>
    let i ← termId x
    let j ← termId y
    let tag : UInt8 := match e with
      | .app .. => 16
      | .forallE .. => 17
      | _ => 18
    append fun b => pair (b.push tag) i j
  | .letE _ t v body _ =>
    let i ← termId t
    let j ← termId v
    let k ← termId body
    append fun b => word (pair (b.push 19) i j) k.toUInt32
  | .bvar i =>
    append (·.push 20)
    u32 i
  | .sort l =>
    let i ← levelId l
    append fun b => word (b.push 21) i.toUInt32
  | .const n ls =>
    need n
    let i ← nameId n
    let args ← ls.mapM levelId
    append fun b => indices (word (b.push 22) i.toUInt32) args
  | .lit (.natVal n) =>
    need `Nat
    if n < 2^32 then append fun b => word (b.push 26) n.toUInt32
    else
      let count := n.log2 / 64 + 1
      if count > 16 * 1024 * 1024 then throw <| IO.userError "worker literal limit"
      if count >= 4096 && (← get).deferImports then
        -- Ticket order is the order of tag 27 records in this frame.
        append (·.push 27)
        u32 (count * 8)
        modify fun s => {s with literals := s.literals.push n}
      else
        append (·.push 23)
        blob (encodeNat n count)
  | .lit (.strVal s) =>
    for n in [`String, `String.ofList, `Char, `Char.ofNat, `List.nil, `List.cons] do need n
    append (·.push 24)
    blob s.toUTF8
  | .proj n i arg =>
    need n
    let a ← nameId n
    let b ← termId arg
    if i >= 2^32 then throw <| IO.userError "projection exceeds the wire format"
    append fun buf => word (pair (buf.push 25) a i) b.toUInt32
  let id := (← get).terms.size
  modify fun s => {s with terms := s.terms.insert ⟨e⟩ id}
  return id

private def references (names : List Name) : Emit (List Nat) :=
  names.mapM fun n => do need n; nameId n

private def emitConst (c : ConstantInfo) (imported : Bool) : Emit Unit := do
  if c.isUnsafe || c.isPartial then throw <| IO.userError s!"unsafe dependency {c.name}"
  let name ← nameId c.name
  let levels ← c.levelParams.mapM nameId
  let ty ← termId c.type
  let header := fun (tag : UInt8) => append fun buf =>
    word (indices (word (buf.push tag) name.toUInt32) levels) ty.toUInt32
  match c with
  | .axiomInfo _ => header 32
  | .defnInfo v =>
    let rhs ← termId v.value
    let h := match v.hints with
      | .opaque => 0
      | .regular n => n
      | .abbrev => 4294967295
    header 33
    u32 rhs
    u32 h.toNat
  | .thmInfo _ | .opaqueInfo _ =>
    -- Proofs and opaque bodies cannot unfold in an imported context.
    -- Local declarations always include their complete implementations.
    if imported then header 32
    else
      let some e := c.value? (allowOpaque := true) | throw <| IO.userError "missing local value"
      let rhs ← termId e
      header (if c matches .thmInfo _ then 34 else 35)
      u32 rhs
  | .inductInfo v =>
    let all ← references v.all
    let ctors ← references v.ctors
    header 36
    append fun b => indices b all
    u32 v.numParams
    u32 v.numIndices
    append fun b => indices b ctors
    u32 v.numNested
    append fun b => (b.push v.isRec.toUInt8).push v.isReflexive.toUInt8
  | .ctorInfo v =>
    need v.induct
    let owner ← nameId v.induct
    header 37
    u32 owner
    u32 v.cidx
    u32 v.numParams
    u32 v.numFields
  | .recInfo v =>
    let all ← references v.all
    let rules ← v.rules.mapM fun rule => do
      need rule.ctor
      pure (← nameId rule.ctor, rule.nfields, ← termId rule.rhs)
    header 38
    append fun b => indices b all
    u32 v.numParams
    u32 v.numIndices
    u32 v.numMotives
    u32 v.numMinors
    append (·.push v.k.toUInt8)
    u32 rules.length
    for (ctor, fields, rhs) in rules do
      u32 ctor
      u32 fields
      u32 rhs
  | .quotInfo v =>
    header 39
    append fun b => b.push <| match v.kind with
      | .type => 0
      | .ctor => 1
      | .lift => 2
      | .ind => 3

private def encode (base : Kernel.Environment) (delta : Array ConstantInfo)
    (pull : Bool) : Emit Unit := do
  for c in delta do modify fun s => {s with seen := s.seen.insert c.name}
  for c in delta do emitConst c false
  -- All local declarations, including their nested numerals, are inline.
  modify fun s => {s with deferImports := pull}
  while let some n := (← get).pending.back? do
    modify fun s => {s with pending := s.pending.pop}
    let some c := base.find? n | throw <| IO.userError s!"unknown imported constant {n}"
    emitConst c true
  append (·.push 0)
  let tail := (← get).buffer
  unless tail.isEmpty do send tail

/-- The caller may restore the delta only after a positive acknowledgement.
    The parent rejects missing, extra, partial or unacknowledged frames. -/
def check (base : Kernel.Environment) (delta : Array ConstantInfo)
    (pull : Bool := false) : IO Unit := do
  let out ← IO.getStdout
  out.putStrLn (Json.mkObj [("state", "kernel"), ("version", toJson (if pull then 2 else 1)),
    ("count", toJson delta.size)]).compress
  out.flush
  let literals ← try
    let (_, encoded) ← (encode base delta pull).run {}
    pure encoded.literals
  catch e =>
    out.write (word .empty 4294967295)
    out.flush
    throw e
  send .empty
  out.flush
  let input ← IO.getStdin
  repeat
    let reply := Json.parse (← input.getLine)
    let ticket := reply.bind fun json => json.getObjValAs? Nat "literal"
    if let some id := ticket.toOption then
      let some n := literals[id]? | throw <| IO.userError "unknown imported literal"
      let bytes := encodeNat n (n.log2 / 64 + 1)
      out.write (pair .empty id bytes.size)
      out.write bytes
      out.flush
    else
      let acknowledged := reply.bind fun json => json.getObjValAs? Bool "replayVerified"
      unless acknowledged.toOption == some true do
        throw <| IO.Error.otherError 0 "independent replay failed"
      return

end Leck.KernelStream
