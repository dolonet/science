import WideOrder

namespace Andreev.Bit

theorem point_epsilon (u : UniversalFamily) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {q k : ℕ} {a : ℝ}, 0 ≤ a → a ≤ ε * pointBound q k →
      (48504000000 : ℝ) * a ≤ pointBound q k ∧ (u.constant : ℝ) * a ≤ pointBound q k := by
  let C : ℝ := 48504000000 + (u.constant : ℝ)
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨1 / C, one_div_pos.mpr hC, ?_⟩
  intro q k a ha h
  have hscaled : C * a ≤ pointBound q k := by
    rw [one_div, inv_mul_eq_div] at h
    exact (mul_comm a C) ▸ (le_div_iff hC).mp h
  have hconstant : 0 ≤ (u.constant : ℝ) := Nat.cast_nonneg _
  have hsingle : (48504000000 : ℝ) ≤ C := by
    simpa only [add_zero] using add_le_add_left hconstant (48504000000 : ℝ)
  have hfamily : (u.constant : ℝ) ≤ C := by dsimp [C]; linarith
  exact ⟨(mul_le_mul_of_nonneg_right hsingle ha).trans hscaled,
    (mul_le_mul_of_nonneg_right hfamily ha).trans hscaled⟩

end Andreev.Bit

#print axioms Andreev.Bit.point_epsilon
