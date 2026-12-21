import ProgramCostLists
import CostLog

open DG285.ProgramCost

namespace Andreev.Cost

theorem width_log {w L t H k : ℕ} (hH : 1 ≤ H) (hw : 0 < w)
    (h : w ^ (L * t) ≤ (2 * H) ^ (k + 1)) :
    (L : ℝ) * t * Real.logb 2 w ≤ (k + 1 : ℝ) * Real.logb 2 ((2 : ℝ) * H) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hH' : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  have hwidth : (0 : ℝ) < 2 * H := mul_pos (by norm_num) hH'
  have hp : (w : ℝ) ^ (L * t) ≤ ((2 : ℝ) * H) ^ (k + 1) := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le hb (pow_pos hw' _) hp
  simpa only [Real.logb_pow hw', Real.logb_pow hwidth, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one] using hl

theorem or_width {K : Type*} [Field K] [Fintype K] [DecidableEq K] {S : Finset K}
    {n k H : ℕ} (T : Table S n) (u : Program S) (hH : 1 ≤ H)
    (small : ∀ i b, (T.dataList i b).card ≤ H)
    (accepted : ∀ x : Input n, x ≠ (fun _ => false) → Accepts T k u x) :
    (n : ℝ) - 1 ≤ (k + 1 : ℝ) * Real.logb 2 ((2 : ℝ) * H) := by
  have hb : (1 : ℝ) < 2 := by norm_num
  by_cases hk : k < n
  · have hn : 1 ≤ n := by omega
    have hpow : 2 ^ (n - 1) ≤ 2 ^ n - 1 := by
      conv_rhs => rw [show n = (n - 1) + 1 by omega, pow_succ]
      have hpos : 0 < 2 ^ (n - 1) := pow_pos (by decide : 0 < (2 : ℕ)) _
      omega
    have h := hpow.trans (or_data_width_bound T u hk H small accepted)
    have hl := width_log (L := n - 1) (t := 1) hH (by decide : 0 < (2 : ℕ))
      (by simpa only [Nat.mul_one] using h)
    simpa only [Nat.cast_sub hn, Nat.cast_one, Nat.cast_ofNat, mul_one,
      Real.logb_self_eq_one hb] using hl
  · have hkn : (n : ℝ) ≤ k := by exact_mod_cast (show n ≤ k by omega)
    have hH' : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hlog : 1 ≤ Real.logb 2 ((2 : ℝ) * H) := by
      rw [← Real.logb_self_eq_one hb]
      exact Real.logb_le_logb_of_le hb (by norm_num) (by linarith)
    calc
      (n : ℝ) - 1 ≤ k + 1 := by linarith
      _ = ((k : ℝ) + 1) * 1 := (mul_one _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left hlog (by positivity)

end Andreev.Cost

#print axioms Andreev.Cost.width_log
#print axioms Andreev.Cost.or_width
