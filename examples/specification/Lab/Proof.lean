import Lab.Spec

theorem Lab.answer : Lab.IsZero ⟨0⟩ := rfl
theorem Lab.refutes : ¬ (0 = 1) := by decide
