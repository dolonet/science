import CostJohnson

namespace Andreev.ListWidth
open DG285.Plane

theorem ratio {q H : ℕ} (hq : 2 ≤ q) {ε : ℝ} (he : 0 < ε)
    (small : (H : ℝ) ≤ ε * Real.sqrt ((q : ℝ) * Real.logb 2 q)) :
    (H : ℝ) * ((johnson q : ℝ) + 1/2) ≤ ε * q := by
  let root := Real.sqrt ((q : ℝ) * Real.logb 2 q)
  have hq_one : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hq_pos : 0 < (q : ℝ) := by linarith
  have htwo : 1 < (2 : ℝ) := by norm_num
  have log_pos : 0 < Real.logb 2 q := Real.logb_pos htwo hq_one
  have log_le : Real.logb 2 q ≤ q := by
    have pow_le : (q : ℝ) ≤ (2 : ℝ)^q := by
      exact_mod_cast (Nat.lt_two_pow q).le
    have h := Real.logb_le_logb_of_le htwo hq_pos pow_le
    rwa [Real.logb_pow (by norm_num : (0 : ℝ) < 2), Real.logb_self_eq_one htwo, mul_one] at h
  have root_le : root ≤ q := by
    refine Real.sqrt_le_iff.mpr ⟨hq_pos.le, ?_⟩
    rw [sq]
    exact mul_le_mul_of_nonneg_left log_le hq_pos.le
  have root_sq : root^2 = (q : ℝ) * Real.logb 2 q :=
    Real.sq_sqrt (mul_nonneg hq_pos.le log_pos.le)
  have johnson_le : root * (johnson q : ℝ) ≤ (q : ℝ) / 2 := by
    have hcap := (Andreev.Cost.johnson_test hq (k := johnson q)).mp le_rfl
    have hscale := mul_lt_mul_of_pos_left hcap hq_pos
    have hroot : 0 ≤ root := Real.sqrt_nonneg _
    have hj : 0 ≤ (johnson q : ℝ) := Nat.cast_nonneg _
    have hsq : (root * (johnson q : ℝ))^2 ≤ ((q : ℝ) / 2)^2 := by
      rw [mul_pow, root_sq]
      nlinarith only [hscale]
    simpa [abs_of_nonneg (mul_nonneg hroot hj), abs_of_nonneg (show 0 ≤ (q : ℝ) / 2 by positivity)]
      using sq_le_sq.mp hsq
  calc
    (H : ℝ) * ((johnson q : ℝ) + 1/2) ≤ ε * root * ((johnson q : ℝ) + 1/2) :=
      mul_le_mul_of_nonneg_right small (by positivity)
    _ = ε * (root * (johnson q : ℝ) + root / 2) := by ring
    _ ≤ ε * q := mul_le_mul_of_nonneg_left (by linarith) he.le

#print axioms Andreev.ListWidth.ratio
end Andreev.ListWidth
