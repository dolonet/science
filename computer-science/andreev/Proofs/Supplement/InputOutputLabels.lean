import GateSpec

namespace Andreev.MatrixGate

open DG285.Grid Matrix

variable {F : Type} [Field F] {n s : ℕ}

/-- An input used as output keeps both singleton labels.  Its matrix row
is zero for every record, so only the second label can pass. -/
theorem output_labels (c : Circuit n s) (i : Fin n) (ho : c.input i = c.output)
    (u : F) (d : Fin s → F) :
    mark F c i false = (0, 1) ∧ mark F c i true = (1, 0) ∧
    rule c u (c.input i) 0 1 ∧ rule c u (c.input i) 1 0 ∧
    ((d (c.input i), (mat c u *ᵥ d) (c.input i)) ≠ mark F c i false) ∧
    (rule c u (c.input i) (d (c.input i)) ((mat c u *ᵥ d) (c.input i)) ↔
      d (c.input i) = 1) := by
  have zero : mark F c i false = (0,1) := by simp [mark, ho]
  have one : mark F c i true = (1,0) := by simp [mark]
  have impossible : (d (c.input i), (mat c u *ᵥ d) (c.input i)) ≠ mark F c i false := by
    rw [input_zero, zero]
    simp
  refine ⟨zero, one, (input_rule ..).mpr ⟨false, zero.symm⟩,
    (input_rule ..).mpr ⟨true, one.symm⟩, impossible, ?_⟩
  rw [input_rule]
  constructor
  · rintro ⟨b,h⟩
    cases b
    · exact (impossible h).elim
    · exact congrArg Prod.fst (h.trans one)
  · intro h
    exact ⟨true, by rw [input_zero,h,one]⟩

#print axioms output_labels

end Andreev.MatrixGate
