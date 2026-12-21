import WideBudget

namespace Andreev.Bit

theorem fixed_budget {s q k d a : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (room : (48504000000 : ℝ) * s * Real.logb 2 q ≤
      min (k : ℝ) (min (d : ℝ) (((q : ℝ) - k) / a))) (ha : 0 < a) :
    12126000000 * (s + 1) * (Nat.log 2 q + 1) ≤ d ∧
    12126000000 * (s + 1) * (Nat.log 2 q + 1) * a + k ≤ q := by
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hqPos : (0 : ℝ) < q := by positivity
  have hlogOne : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) hqReal
  have hlogNat : (Nat.log 2 q : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le hbase hqPos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
  have hlogSucc : (Nat.log 2 q : ℝ) + 1 ≤ 2 * Real.logb 2 q := by linarith
  have hsSucc : (s : ℝ) + 1 ≤ 2 * s := by
    exact_mod_cast (show s + 1 ≤ 2 * s by omega)
  let budget := 12126000000 * (s + 1) * (Nat.log 2 q + 1)
  have hbudget : (budget : ℝ) ≤ (48504000000 : ℝ) * s * Real.logb 2 q := calc
    (budget : ℝ) ≤ (12126000000 : ℝ) * (2 * s) * (2 * Real.logb 2 q) := by
      dsimp [budget]
      push_cast
      exact mul_le_mul (mul_le_mul_of_nonneg_left hsSucc (by positivity))
        hlogSucc (by positivity) (by positivity)
    _ = _ := by ring
  have hdGap := le_min_iff.mp (le_min_iff.mp room).2
  have haReal : (0 : ℝ) < a := by exact_mod_cast ha
  have hgap := (le_div_iff haReal).mp (hbudget.trans hdGap.2)
  change budget ≤ d ∧ budget * a + k ≤ q
  exact ⟨by exact_mod_cast hbudget.trans hdGap.1,
    by exact_mod_cast le_sub_iff_add_le.mp hgap⟩

end Andreev.Bit

#print axioms Andreev.Bit.fixed_budget
