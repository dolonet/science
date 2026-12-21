import LiftPowers

namespace Andreev.Nonprime

theorem low_threshold {q k n : ℕ} {t : ℝ} (pos : 1 ≤ t)
    (fit : (n : ℝ) ≤ t^2) (wide : 3*t ≤ root 3 q)
    (large : q/3 < k) : n ≤ k := by
  have ht : 0 ≤ 3*t := by linarith
  have hcube := pow_le_pow_left ht wide 3
  rw [root_pow q (by decide : (3 : ℕ) ≠ 0)] at hcube
  have hsq : 3*t^2 ≤ (3*t)^3 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr pos) (sq_nonneg t)]
  have hn : (3*n : ℝ) ≤ q := by linarith
  have hnNat : 3*n ≤ q := by exact_mod_cast hn
  omega

end Andreev.Nonprime

#print axioms Andreev.Nonprime.low_threshold
