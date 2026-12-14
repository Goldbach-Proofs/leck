# Small replay fixtures

Each file is a complete lean4export 3.1 stream. Run `cargo test --locked input::tests` in the kernel crate. The tests also transform the streams in memory, so both sides of a boundary can be exercised with the same declarations.

- `box-prop.ndjson` contains a one-field predicate with a proof argument. See `large_elimination_does_not_license_prop_eta` for the Lean source. A theorem exposing the constructor reduces. An opaque witness and an arbitrary premise stay stuck.
- `imax-prop.ndjson` contains `Bool` and a predicate with a data field in `Sort (imax 1 0)`. This is a positive test. See [lean-0014](https://github.com/sflean/leanbugs/blob/a92a71e9f924a882097054d4437f6de8fe2f3331/bugs/lean-0014.lean).
- `annotation-elim.ndjson` contains two declarations. A definition named `autoParam` returns its second argument. A predicate that stores data then claims an eliminator into arbitrary universes. The checker must reject that eliminator even if the annotation's first argument says `Prop`. See [lean-0026](https://github.com/sflean/leanbugs/blob/a92a71e9f924a882097054d4437f6de8fe2f3331/bugs/lean-0026.lean).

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

A dependent pair can contain a nested, indexed family. This smaller variant of the `Sig` shape in [nano-lean's mutation suite](https://github.com/sdiehl/nano-lean/blob/cd5f470d6be6cd921842e9d119eaa60cf89604ae/tests/fixtures/mutate/NestedShapes.lean) reproduces the substitution case without arrays, arithmetic or recursion on naturals. Export `nested-index.ndjson` with `leanexport Dep -- Node`.

```lean
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false
inductive Fiber (A : Type) : Prop → Type where | mk (x : A) : Fiber A True
inductive PairF (F : Prop → Type) : Type where | mk (p : Prop) (v : F p)
inductive Node : Type where | leaf | mk (children : PairF (fun p => Fiber Node p))
```

The two LeanBugs cases were exported from in-memory declarations with Lean 4.36.0, limited to the relevant predicate and its dependencies, with example names changed. LeanBugs copyright 2026 the leanbugs contributors, [Apache-2.0](https://github.com/sflean/leanbugs/blob/a92a71e9f924a882097054d4437f6de8fe2f3331/LICENSE).

## Conversion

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
