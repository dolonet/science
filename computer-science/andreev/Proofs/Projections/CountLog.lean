import WordCuts
import LogMargin

namespace Andreev.Cuts

theorem count_log (n q k : ℕ) (hq : 2 ≤ q) (support : 2^(6*n) ≤ q^(k+1))
    (records : 2^(6*n) ≤ q^(q-k) * 2^(4*n)) :
    2*(n : ℝ) ≤ min ((k : ℝ)+1) ((q-k : ℕ) : ℝ) * Real.logb 2 q := by
  have base : (1 : ℝ) < 2 := by norm_num
  have qGe : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have qPos : (0 : ℝ) < q := by linarith
  have log_bound {a b : ℕ} (h : 2^a ≤ q^b) :
      (a : ℝ) ≤ (b : ℝ) * Real.logb 2 q := by
    have hReal : (2 : ℝ)^a ≤ (q : ℝ)^b := by exact_mod_cast h
    have logs := Real.logb_le_logb_of_le base (pow_pos (by norm_num) a) hReal
    simpa [Real.logb_pow (by norm_num : (0 : ℝ) < 2), Real.logb_pow qPos,
      Real.logb_self_eq_one base] using logs
  have exponent : 6*n = 2*n + 4*n := by omega
  rw [exponent, pow_add] at records
  have recordBound := log_bound (Nat.le_of_mul_le_mul_right records (by positivity))
  have supportBound := log_bound support
  push_cast at recordBound supportBound
  rw [min_mul_of_nonneg _ _ (Real.logb_nonneg base (base.le.trans qGe))]
  exact le_min (by linarith) recordBound

end Andreev.Cuts

#print axioms Andreev.Cuts.count_log
