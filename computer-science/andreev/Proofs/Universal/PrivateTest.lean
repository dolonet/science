import PrivatePanel

namespace Andreev.Bit

open DG29.TraceControls

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

namespace BitFrame

theorem private_pin (e : BitFrame F m) (hm : 0 < m) (pin : Prop)
    (b : Bit) (v w : F) (hp : pin) :
    e.PrivateRule hm pin b v w ↔ e.lowBit hm v = b := by
  simp [PrivateRule, hp]

theorem private_data (e : BitFrame F m) (hm : 0 < m) (pin : Prop)
    (b : Bit) (v w : F) (hp : ¬pin) :
    e.PrivateRule hm pin b v w ↔ (∃ t : Bool, v = if t then 1 else 0) ∧ w = 0 := by
  have h : (v = 0 ∨ v = 1) ↔ ∃ t : Bool, v = if t then 1 else 0 := by
    constructor
    · rintro (h | h)
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    · rintro ⟨t, h⟩
      cases t
      · exact Or.inl h
      · exact Or.inr h
  simp only [PrivateRule, hp, false_implies, true_and, not_false_eq_true, true_implies]
  exact and_congr h Iff.rfl

theorem private_test (e : BitFrame F m) (hm : 0 < m) (pin : Prop)
    (b : Bit) (v w : F) (z : w = 0) (bit : v = 0 ∨ v = 1) :
    e.PrivateRule hm pin b v w ↔ (pin → scalarBit (truthBit (v = 1)) = b) := by
  have read : e.lowBit hm v = scalarBit (truthBit (v = 1)) := by
    rcases bit with rfl | rfl
    · have h : truthBit ((0 : F) = 1) = false := by simp [truthBit]
      rw [h]
      exact e.low_scalar hm false
    · rw [(truthBit_iff _).2 (rfl : (1 : F) = 1)]
      exact e.low_scalar hm true
  simp [PrivateRule, bit, z, read]

end BitFrame

end Andreev.Bit

#print axioms Andreev.Bit.BitFrame.private_pin
#print axioms Andreev.Bit.BitFrame.private_data
#print axioms Andreev.Bit.BitFrame.private_test
