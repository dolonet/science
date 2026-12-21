import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Andreev.Cost

theorem switch_log {q k b : ℕ} (hq : 2 ≤ q) (hk : k < q)
    (h : q ^ (b - (q - k - 1)) ≤ 2 ^ b) :
    (b : ℝ) * (1 - 1 / Real.logb 2 q) ≤ (q : ℝ) - k - 1 := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hq' : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hqpos : (0 : ℝ) < q := lt_trans zero_lt_one hq'
  have hlog := Real.logb_pos hb hq'
  have hp : (q : ℝ) ^ (b - (q - k - 1)) ≤ (2 : ℝ) ^ b := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le hb (pow_pos hqpos _) hp
  rw [Real.logb_pow hqpos, Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one hb, mul_one] at hl
  have hdiff : ((b - (q - k - 1) : ℕ) : ℝ) ≤ b / Real.logb 2 q :=
    (le_div_iff hlog).2 hl
  have hsum : (b : ℝ) ≤ ((b - (q - k - 1) : ℕ) : ℝ) + ((q - k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show b ≤ b - (q - k - 1) + (q - k - 1) by omega)
  rw [Nat.cast_sub (show 1 ≤ q - k by omega), Nat.cast_sub hk.le, Nat.cast_one] at hsum
  rw [mul_sub, mul_one, mul_one_div]
  linarith

theorem choice_log {w L t b : ℕ} (hw : 0 < w) (h : w ^ (L * t) ≤ 2 ^ b) :
    (L : ℝ) * t * Real.logb 2 w ≤ b := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hp : (w : ℝ) ^ (L * t) ≤ (2 : ℝ) ^ b := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le hb (pow_pos hw' _) hp
  simpa only [Real.logb_pow hw', Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one hb, Nat.cast_mul, mul_one] using hl

end Andreev.Cost

#print axioms Andreev.Cost.switch_log
#print axioms Andreev.Cost.choice_log
