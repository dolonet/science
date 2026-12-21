import CostJohnson
import LogMargin

namespace Andreev.Direct

theorem small_order_log {δ : ℝ} (hd : 0 < δ) :
    ∃ N : ℕ, ∀ m q : ℕ, N ≤ m → 2 ≤ q →
      (q : ℝ) ≤ (m : ℝ)^2 * (Real.logb 2 m)^2 →
      Real.logb 2 q ≤ (2+δ) * Real.logb 2 m := by
  obtain ⟨N, hN⟩ :=
    Andreev.Network.log_margin (r := δ / 3) (by linarith)
  refine ⟨max 1 N, ?_⟩
  intro m q hm hq hmq
  have hmPos : (0 : ℝ) < m := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 N).trans hm))
  have hqPos : (0 : ℝ) < q := by
    exact_mod_cast (lt_of_lt_of_le (by decide : 0 < (2 : ℕ)) hq)
  have hmargin := hN m ((le_max_right 1 N).trans hm)
  rw [show 3 * (δ / 3) = δ by ring] at hmargin
  have hlogSq : (Real.logb 2 m)^2 ≤ (m : ℝ)^δ := by
    nlinarith [sq_nonneg (Real.logb 2 m)]
  have hqPow : (q : ℝ) ≤ (m : ℝ)^(2+δ : ℝ) := by
    rw [Real.rpow_add hmPos, Real.rpow_two]
    exact hmq.trans (mul_le_mul_of_nonneg_left hlogSq (sq_nonneg _))
  calc
    Real.logb 2 q ≤ Real.logb 2 ((m : ℝ)^(2+δ : ℝ)) :=
      Real.logb_le_logb_of_le (by norm_num) hqPos hqPow
    _ = (2+δ) * Real.logb 2 m := Real.logb_rpow_eq_mul_logb_of_pos hmPos

end Andreev.Direct

#print axioms Andreev.Direct.small_order_log
