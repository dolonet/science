import ReadOffsets

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls

theorem spill_read {F : Type} [Field F] [Algebra Bit F] [CharP F 2] {m d r : ℕ}
    (e : BitFrame F m) (s : Tags d r) (u v : Place d)
    (time : v.1.val + 1 = u.1.val ∨ (v.1.val = 0 ∧ u.1.val = 0))
    (role : v.2.2 = false) (step : Shift (physical v) (physical u)) :
    ∃ c : Spill, siteCode e s u + e.alpha * siteCode e s v = spillOffset e d r c := by
  have tagStep : Shift (s.tag v.1) (s.tag u.1) := by
    rcases time with next | ⟨priorZero, currentZero⟩
    · exact s.step v.1 u.1 next.symm
    · rw [s.zero v.1 priorZero, s.zero u.1 currentZero]
      intro _ _ _
      rfl
  obtain ⟨positionLow, positionHigh, positionEq⟩ := digit_spill e 0 step
  obtain ⟨tagLow, tagHigh, tagEq⟩ := digit_spill e d tagStep
  simp only [zero_add, pow_zero] at positionEq
  refine ⟨(positionLow, xor positionHigh tagLow, xor tagHigh u.2.2), ?_⟩
  simp only [siteCode, placeCode, spillOffset, role, show scalarBit false = 0 by rfl,
    zero_smul, add_zero, scalarBit_xor, add_smul]
  linear_combination positionEq + tagEq

#print axioms Andreev.Direct.spill_read

end Andreev.Direct
