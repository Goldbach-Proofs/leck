namespace Diamond
inductive Tag where
  | zero
  | succ (n : Tag)

def value : Nat := 7
theorem base : value = 7 := rfl
end Diamond
