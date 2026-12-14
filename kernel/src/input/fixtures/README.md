# Small replay fixtures

Each file is a complete lean4export 3.1 stream. Run `cargo test --locked input::tests` in the kernel crate. The tests also transform the streams in memory, so both sides of a boundary can be exercised with the same declarations.

- `box-prop.ndjson` contains a one-field predicate with a proof argument. See `large_elimination_does_not_license_prop_eta` for the Lean source. A theorem exposing the constructor reduces. An opaque witness and an arbitrary premise stay stuck.
- `ticket.ndjson` contains one predicate. Generate it with `leanexport TicketCase -- Ticket` from the code below. The tests vary the result universe, motive and field annotation independently. Storing an arbitrary value in a proposition restricts elimination to propositions. An annotation on its data field must preserve the type of the field.

```lean
prelude
inductive Ticket (α : Type) : Prop where
  | issue (item : α)
```

Related kernel regressions include [universe normalization](https://github.com/sflean/leanbugs/blob/a92a71e9f924a882097054d4437f6de8fe2f3331/bugs/lean-0014.lean) and [annotation erasure](https://github.com/sflean/leanbugs/blob/a92a71e9f924a882097054d4437f6de8fe2f3331/bugs/lean-0026.lean).

The `nested.ndjson` fixture isolates a nested occurrence. Generate it with `leanexport Nest -- wrap Tree` from the following declarations. The test changes the single shared field expression to exercise delta, beta and zeta reduction, including a discarded argument.

```lean
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
inductive Layer (X : Type) : Type where | leaf | edge : X → Layer X
def wrap (X : Type) := Layer X
inductive Tree : Type where | mk : Layer Tree → Tree
```

A dependent pair can contain a nested, indexed family. Here the parameter `Node` is fixed but the index `p` is bound locally. See also the dependent pair in [NestedShapes](https://github.com/sdiehl/nano-lean/blob/cd5f470d6be6cd921842e9d119eaa60cf89604ae/tests/fixtures/mutate/NestedShapes.lean). Export `nested-index.ndjson` with `leanexport Dep -- Node`.

```lean
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
inductive Fiber (A : Type) : Prop → Type where | mk (x : A) : Fiber A True
inductive PairF (F : Prop → Type) : Type where | mk (p : Prop) (v : F p)
inductive Node : Type where | leaf | mk (children : PairF (fun p => Fiber Node p))
```

## Conversion

`open-arithmetic.ndjson` compares `Nat.succ x` with `x + 1` where `x` is an open computation. Reducing the shared operand first used to exhaust the recursion stack. Generate it with `leanexport Step -- s`.

```lean
theorem s (n : Nat) : Nat.succ (Nat.add n (nat_lit 1000000000000)) = Nat.add (Nat.add n (nat_lit 1000000000000)) (nat_lit 1) := rfl
```

The positive examples are exported directly. The negative cases keep the proof and replace only the declared type, with the type of `hi` or `swap` respectively.

`successor-chain.ndjson` uses `leanexport Grow -- hi keep`. The mismatch used to hit the conversion depth limit.

```lean
set_option autoImplicit false
def grow (n i : Nat) : Nat := @Nat.rec (fun _ => Nat → Nat) (fun a => Nat.succ a) (fun _ k a => k (k a)) n i
axiom Tag : Nat → Prop
axiom lo : Tag (grow 18 0)
axiom hi : Tag (grow 18 1)
theorem keep : Tag (grow 18 0) := lo
```

`pair-eta.ndjson` uses `leanexport PairCase -- swap same`. Rebuilding an object from projections in order is valid. Swapping projections is not.

```lean
set_option autoImplicit false
structure Pair where
  a : Prop
  b : Prop
axiom P : Prop
axiom Q : Prop
def obj : Pair := ⟨P, Q⟩
axiom Mark : Pair → Prop
axiom orig : Mark obj
theorem same : Mark ⟨obj.a, obj.b⟩ := orig
axiom swap : Mark ⟨obj.b, obj.a⟩
```

## Quotients, K-elimination, Mutual Inductives and Projections

- `quotient.ndjson` uses `leanexport Quotient -- liftReduces liftStuck indTarget indStuck`. It exercises all four `Quot` declarations, `Quot.lift` and `Quot.ind` reduction on `Quot.mk`, and stuckness on an abstract quotient value. The tests mutate the `Eq` dependency, universe counts, kinds, and types individually.

```lean
import Init.Prelude
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
axiom Key : Type
axiom edge : Key → Key → Prop
axiom k : Key
axiom result : Key
axiom Property : Key → Prop
axiom got : Property result
axiom q : Quot edge
noncomputable def readBack (x : Quot edge) : Key :=
  Quot.lift (fun _ => result) (fun _ _ _ => rfl) x
theorem liftReduces : Property (readBack (Quot.mk edge k)) := got
axiom liftStuck : Property (readBack q)
inductive BoxQ (p : Prop) : Prop where
  | mk (h : p)
axiom Hold : Prop
axiom hold : Hold
noncomputable def viaInd (x : Quot edge) : Key :=
  BoxQ.rec (motive := fun _ => Key) (fun _ => result)
    (Quot.ind (β := fun _ => BoxQ Hold) (fun _ => BoxQ.mk hold) x)
axiom indTarget : Property (viaInd (Quot.mk edge k))
axiom indStuck : Property (viaInd q)
```

- `k-elim.ndjson` uses `leanexport KElim -- kSame kDiff`. `chain` nests 20 doublings of `Eq.trans` (`2^20` steps if forced). K-elimination checks endpoint convertibility before forcing the proof argument, so `kSame` succeeds immediately while `kDiff` (`Eq a b`) must be rejected.

```lean
prelude
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
universe u
inductive Eq {α : Sort u} (a : α) : α → Prop where
  | refl : Eq a a
axiom Item : Type
axiom a : Item
axiom b : Item
axiom Tag : Item → Prop
axiom tagA : Tag a
axiom same : Eq a a
axiom diff : Eq a b
noncomputable def trans {α : Sort u} {x y z : α} (h1 : Eq x y) (h2 : Eq y z) : Eq x z :=
  Eq.rec (motive := fun w _ => Eq x w) h1 h2
noncomputable def step (h : Eq a a) : Eq a a := trans h h
noncomputable def chain : Eq a a :=
  step (step (step (step (step (step (step (step (step (step
    (step (step (step (step (step (step (step (step (step (step same)))))))))))))))))))
theorem kSame : Tag (Eq.rec (motive := fun _ _ => Item) a chain) := tagA
axiom kDiff : Tag (Eq.rec (motive := fun _ _ => Item) a diff)
```

- `mutual-ind.ndjson` uses `leanexport MutualInd -- sample`. The tests mutate universe parameters, sorts, positivity, constructor field counts/returns, recursor metadata, and iota rules.

```lean
prelude
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
universe u
axiom Tag : Type u
mutual
  inductive Even (α : Type u) : Type u where
    | zero : Even α
    | succ : Odd α → Even α
  inductive Odd (α : Type u) : Type u where
    | succ : Even α → Odd α
end
noncomputable def sample : Even Tag := Even.succ (Odd.succ Even.zero)
```

- `projections.ndjson` uses `leanexport Projections -- projPair projHide useExists useIdx unitEta`. It covers valid projections (including an independent `Prop` field after a data field in `Hide`), unit-like eta (`UnitT`), indexed projections on saturated single-constructor families ([Lean 4.36 `infer_proj`](https://github.com/leanprover/lean4/blob/v4.36.0/src/kernel/type_checker.cpp#L231-L256)), and single-mutation rejections for multi-constructor inductives, wrong structure names, out-of-range fields, and data/dependent projections from `Prop`.

```lean
import Init.Prelude
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
inductive Tag : Type where
  | tt
  | ff
inductive UnitT : Type where
  | unit
inductive Pair (α : Type) : Type where
  | mk (fst : α) (snd : α)
inductive ExistsP (α : Type) (P : α → Prop) : Prop where
  | intro (w : α) (h : P w)
inductive Hide (α : Type) (Q : Prop) : Prop where
  | mk (a : α) (q : Q)
inductive Idx : Tag → Type where
  | mk (x : Tag) : Idx Tag.tt
def projPair (p : Pair Tag) : Tag := p.1
theorem projHide (Q : Prop) (h : Hide Tag Q) : Q := h.2
theorem useExists (α : Type) (P : α → Prop) (h : ExistsP α P) : ExistsP α P := h
def useIdx (_v : Idx Tag.tt) : Tag := Tag.tt
theorem unitEta (x y : UnitT) : x = y := rfl
```
