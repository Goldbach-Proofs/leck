-- Only the successor is needed. Forcing the power hits the allocation guard.
theorem symbolic : ∃ v : Nat, 1 ≤ v := by
  let a : Nat := 16777217
  let v := (2 : Nat) ^ a + 1
  exact ⟨v, Nat.succ_pos _⟩

theorem demanded : let a : Nat := 10; 2 ^ a = 1024 := by rfl

-- The quotient and divisor are both wide. After removing the common
-- factor, the remainder and divisor are consecutive naturals.
def wideResult (factor : Nat) : Prop :=
  let r := 17 * (2 ^ 4101 + 1 : Nat)
  let d := r + 17
  let q := (2 ^ 8173 + 3 : Nat)
  let n := q * d + r
  n / d = q ∧ n % d = r ∧ Nat.gcd n d = factor

theorem wideArithmetic : wideResult 17 := by
  unfold wideResult
  decide +kernel
def wideArithmeticMismatch : Prop := wideResult 18

def dependent (n : Nat) :=
  let size := n + 1
  let first : Fin size := ⟨0, Nat.succ_pos n⟩
  fun (_ : Nat) => first

theorem captured (n : Nat) : (dependent n 42 : Fin (n + 1)).val = 0 := rfl

theorem shadowed (n : Nat) :
    (let f := Nat.succ; let x := f n; let x := f x; x) = n + 2 := rfl

-- The quotient stays symbolic. Unfolding the outer calls once suffices.
theorem carried (x : Nat) :
    (x + 1000000) / 1000001 + 18446744073709551615 + 1 =
    (x + 1000000) / 1000001 + 18446744073709551616 := rfl

-- A failed comparison of arguments cannot refute an equality of calls.
def firstIndex (n : Nat) (i : Fin (n + 1)) (_tag : Nat) : Nat := i.val
theorem differentDomains (x : Nat) :
    firstIndex x ⟨0, Nat.zero_lt_succ x⟩ 4 =
    firstIndex (x + 1) ⟨0, Nat.zero_lt_succ (x + 1)⟩ 5 := rfl

-- The domain mentions n, even when the two actual arguments both have type Bool.
abbrev Tag (_ : Nat) := Bool
def erased (n : Nat) (b : Tag n) : Prop :=
  (fun (_ : Nat) (_ : Bool) => True) n b
def quotient (x : Nat) := (x + 150000) / 150001
theorem erasedIndex (x y : Nat) (h : erased (quotient x) false) :
    erased (quotient y) true := h

-- Here the two argument types really are different. They cannot be compared
-- in isolation. Both calls can still reduce to the same proposition.
inductive Flag (_ : Nat) where
  | left
  | right
def routed (n : Nat) (b : Flag n) : Prop :=
  (fun (_ : Nat) (_ : Flag n) => True) n b
theorem distinctIndices (x y : Nat) (h : routed (quotient x) .left) :
    routed (quotient y) .right := h

-- Reducing the ignored field would exceed the default Rust recursion depth.
def nested (x : Nat) := Nat.rec (motive := fun _ => Nat) (Nat.succ x)
  (fun _ v => Nat.rec (motive := fun _ => Nat) 0 (fun k _ => Nat.succ k) v) 40000
theorem selectFirst (x y : Nat) :
    ((x, nested x), y).1.1 = ((x, nested y), y).1.1 := Eq.refl _
theorem selectLast (x y : Nat) :
    (x, (nested x, y)).2.2 = (x, (nested y, y)).2.2 := Eq.refl _

-- Unfolding the outer Nat recursion once exposes the same List operation.
-- The recursors both use PProd.fst internally, but run on different data.
-- Neither direction of conversion needs the seed of the search.
def expandBranch (i n : Nat) : List Nat := [n, n + i]
def branches (x : Nat) : Nat → List Nat
  | 0 => if nested x == 0 then [] else [x]
  | k+1 => (branches x k).flatMap (expandBranch k)
theorem expandLast (x : Nat) :
    branches x 2 = (branches x 1).flatMap (expandBranch 1) := Eq.refl _

-- The common filter starts an argument comparison. Probing the unrelated
-- recursion inside flatMap must not prevent that comparison from finishing.
theorem filteredBranches :
    (branches 0 2).filter (fun t => t == 0) =
    ((branches 0 1).flatMap (expandBranch 1)).filter (fun t => t == 0) := Eq.refl _

def prune (x : Nat) : Nat → List Nat
  | 0 => if nested x == 0 then [] else [x]
  | k+1 => (prune x k).filter (fun p => p == k)
theorem pruneLast (x : Nat) :
    (prune x 1).filter (fun p => p == 1) = prune x 2 := Eq.refl _

-- These examples need a deeper stack when compiling the source in Lean.
-- The independent checker can compare the suspended calls directly.
def keepBase (x n : Nat) := Nat.rec (motive := fun _ => Nat) x (fun _ v => v) n
def through (x : Nat) := x
section
set_option maxRecDepth 200000
set_option maxHeartbeats 5000000

theorem hiddenRecursor (x : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ v => v) (nested x) =
    through (keepBase (through x) (nested (through x))) := Eq.refl _
theorem knownConstructor (x : Nat) : Nat.pred (Nat.succ (nested x)) = nested x := Eq.refl _

-- Prod lives in Sort (max (u + 1) (v + 1)). Both matches inspect the
-- same data up to conversion, even with the index still open.
def bundle (x : Nat) := Nat.rec (motive := fun _ => Nat × Nat × Nat)
  (x, 1, x) (fun _ v => v) (nested x)
def middleA (x : Nat) : Nat := match bundle x with | (_, yz) => yz.1
def middleB (x : Nat) : Nat := match bundle (id x) with | (_, yz) => yz.1
theorem openProduct (x : Nat) : middleA x = middleB x := Eq.refl _
end

def chooseMiddle (p : Nat × Nat × Nat) : Nat := match p with | (_, yz) => yz.1
theorem productBranch (p : Nat × Nat × Nat) : chooseMiddle p = p.2.1 := Eq.refl _
def productBranchMismatch : Prop := ∀ p : Nat × Nat × Nat, chooseMiddle p = p.2.2

abbrev hidden (n : Nat) (b : Tag n) : Prop :=
  (fun (_ : Nat) (_ : Bool) => True) n b
theorem unfoldAbbreviation (x y : Nat) (h : hidden (nested x) false) :
    hidden (nested y) true := h

-- Finishing the argument comparison is cheaper than unfolding the shared
-- recursion. The two representations can themselves depend on a local.
def ones (n : Nat) := (List.replicate n 1).foldl (fun a b => a + b) 0
def countFrom (q x : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) q (fun _ v => v+1) (nested x)
theorem sharedMajor (x : Nat) :
    countFrom (ones 128) x = countFrom 128 x := Eq.refl _
theorem openOffset (x y : Nat) :
    countFrom (128 + y) x = countFrom (ones 128 + y) x := Eq.refl _
-- Both arguments differ. The second comparison outlasts a short look-ahead,
-- but ordinary congruence can still settle it without evaluating nested.
theorem lateOffset (x : Nat) :
    countFrom (id x) (ones 155) = countFrom x 155 := Eq.refl _

-- Conversely, unfolding a dependent conditional too early would run
-- the entire search. The hypothesis already selects the first branch.
noncomputable def bounded (x : Nat) :
    Decidable (∃ i : Nat, i < 40000 ∧ x ≤ i) :=
  Nat.decidableExistsLT (p := fun i => x ≤ i) 40000
noncomputable def pick (x : Nat) : Nat :=
  @dite Nat _ (bounded x) (fun _ => 1) (fun _ => 0)
theorem selected (x : Nat) (h : ∃ i : Nat, i < 40000 ∧ x ≤ i) : pick x = 1 :=
  @dite_eq_left _ (bounded x) h Nat (fun _ => 1) (fun _ => 0)

-- Each alternate statement changes a single live input. The negative
-- tests use its type with the original proof, one change per module.
theorem selectedField (p : (Nat × Nat) × Nat) : p.1.1 = p.1.1 := Eq.refl p.1.1
def selectedFieldMismatch : Prop := ∀ p : (Nat × Nat) × Nat, p.1.2 = p.1.1

def firstOf (x y : Nat) := (x, y).1
theorem wrappedFirst (x y : Nat) : (x, y).1 = firstOf x 0 := Eq.refl (x, y).1
def wrappedFirstMismatch : Prop := ∀ x y : Nat, (x, y).1 = firstOf y 0

theorem wrappedBase (x _y n : Nat) :
    Nat.rec (motive := fun _ => Nat) x (fun _ v => v) n = through (keepBase x n) := Eq.refl _
def wrappedBaseMismatch : Prop := ∀ x y n : Nat,
  Nat.rec (motive := fun _ => Nat) x (fun _ v => v) n = through (keepBase y n)

theorem projectedCall (p : (Nat → Nat) × Nat) (x _y : Nat) :
    (id p).1 x = p.1 x := Eq.refl (p.1 x)
def projectedCallMismatch : Prop :=
  ∀ (p : (Nat → Nat) × Nat) (x y : Nat), (id p).1 y = p.1 x

theorem liveIndex (n : Nat) (i _j : Fin (n + 1)) :
    firstIndex n i 0 = firstIndex n i 1 := Eq.refl (firstIndex n i 0)
def liveIndexMismatch : Prop :=
  ∀ (n : Nat) (i j : Fin (n + 1)), firstIndex n i 0 = firstIndex n j 1
