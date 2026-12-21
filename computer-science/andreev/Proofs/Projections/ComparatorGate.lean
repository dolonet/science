import ShiftOrbit

namespace Andreev.Direct

theorem comparator_gate {F A : Type} [Field F] [CharP F 2] [LinearOrder A]
    (e : A ↪ F) (a b c d : A) (z w : F) :
    (c ≤ d ∧ e d = e a + e b + e c ∧ (z = 0 ∨ e b + e c = 0) ∧
      w = 0 ∧ z + e a + e c = 0) ↔
    (c = min a b ∧ d = max a b ∧ z = e a + e c ∧ w = 0) := by
  have eq_of_add_eq_zero {x y : F} (h : x + y = 0) : x = y := by
    calc
      x = x + (y + y) := by rw [CharTwo.add_self_eq_zero, add_zero]
      _ = y := by rw [← add_assoc, h, zero_add]
  constructor
  · rintro ⟨hcd, hd, hzbranch, hw, hlast⟩
    have hz : z = e a + e c := eq_of_add_eq_zero (by rwa [← add_assoc])
    rcases hzbranch with hzero | hbc
    · have hca : c = a := (e.injective
        (eq_of_add_eq_zero (by simpa only [hzero, zero_add] using hlast))).symm
      subst c
      have hdb : d = b := e.injective (by
        simpa only [add_right_comm (e a) (e b) (e a),
          CharTwo.add_self_eq_zero, zero_add] using hd)
      subst d
      exact ⟨(min_eq_left hcd).symm, (max_eq_right hcd).symm, hz, hw⟩
    · have hcb : c = b := (e.injective (eq_of_add_eq_zero hbc)).symm
      subst c
      have hda : d = a := e.injective (by
        simpa only [add_assoc, CharTwo.add_self_eq_zero, add_zero] using hd)
      subst d
      exact ⟨(min_eq_right hcd).symm, (max_eq_left hcd).symm, hz, hw⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      refine ⟨hab, ?_, Or.inl (CharTwo.add_self_eq_zero _), rfl, ?_⟩
      · rw [add_right_comm, CharTwo.add_self_eq_zero, zero_add]
      · simp only [CharTwo.add_self_eq_zero, zero_add]
    · rw [min_eq_right hba, max_eq_left hba]
      refine ⟨hba, ?_, Or.inr (CharTwo.add_self_eq_zero _), rfl, ?_⟩
      · rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      · rw [add_assoc, CharTwo.add_self_eq_zero]

end Andreev.Direct

#print axioms Andreev.Direct.comparator_gate
