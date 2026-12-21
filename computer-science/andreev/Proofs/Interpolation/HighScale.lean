import WideBudget

namespace Andreev.Bit

theorem high_scale {s q m : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (size : 1000 * m ≤ 12126000000 * (s + 1) * (Nat.log 2 q + 1)) :
    1000 * (m : ℝ) ≤ 48504000000 * s * Real.logb 2 q := by
  have base : (1 : ℝ) < 2 := by norm_num
  have qReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have logOne : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one base]
    exact Real.logb_le_logb_of_le base (by norm_num) qReal
  have logNat : (Nat.log 2 q : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le base (by positivity), Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
  have logSucc : (Nat.log 2 q : ℝ) + 1 ≤ 2 * Real.logb 2 q := by linarith
  have sSucc : (s : ℝ) + 1 ≤ 2 * s := by
    exact_mod_cast (show s + 1 ≤ 2 * s by omega)
  calc
    _ ≤ (12126000000 : ℝ) * ((s : ℝ) + 1) * ((Nat.log 2 q : ℝ) + 1) := by
      exact_mod_cast size
    _ ≤ (12126000000 : ℝ) * (2 * s) * (2 * Real.logb 2 q) :=
      mul_le_mul (mul_le_mul_of_nonneg_left sSucc (by positivity))
        logSucc (by positivity) (by positivity)
    _ = _ := by ring

end Andreev.Bit

#print axioms Andreev.Bit.high_scale
