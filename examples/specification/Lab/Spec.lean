namespace Lab

structure Reading where
  value : Nat

def IsZero (r : Reading) : Prop := r.value = 0

end Lab
