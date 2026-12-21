import LiftPowers

namespace Andreev.Nonprime

theorem scale_bounds {p h s : ℕ} {t : ℝ} (hp : 2 ≤ p) (hh : 2 ≤ h) (hs : 2 ≤ s)
    (size : (s : ℝ) * Real.logb 2 ((p^h : ℕ) : ℝ) ≤ t) :
    1 ≤ t ∧ (s : ℝ) ≤ t ∧ ((↑(h*s : ℕ)) : ℝ) ≤ t ∧
    ((↑(h*s^2 : ℕ)) : ℝ) ≤ t^2 ∧ ((↑(h^2*s^2 : ℕ)) : ℝ) ≤ t^2 := by
  have hhOne : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hsOne : (1 : ℝ) ≤ s := by exact_mod_cast (show 1 ≤ s by omega)
  have hProduct : (h : ℝ) * s ≤ t :=
    (mul_le_mul_of_nonneg_right (third_log hp) (Nat.cast_nonneg s)).trans
      (by simpa only [mul_comm] using size)
  have hsLeProduct : (s : ℝ) ≤ (h : ℝ) * s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hhOne (Nat.cast_nonneg s)
  have hProductSq : ((h : ℝ) * s)^2 ≤ t^2 :=
    pow_le_pow_left (by positivity) hProduct 2
  have hhSq : (h : ℝ) ≤ (h : ℝ)^2 := by
    simpa only [one_mul, pow_two] using mul_le_mul_of_nonneg_right hhOne (Nat.cast_nonneg h)
  refine ⟨hsOne.trans (hsLeProduct.trans hProduct), hsLeProduct.trans hProduct, ?_, ?_, ?_⟩
  · simpa only [Nat.cast_mul] using hProduct
  · simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow] using
      (mul_le_mul_of_nonneg_right hhSq (sq_nonneg (s : ℝ))).trans
        (by simpa only [mul_pow] using hProductSq)
  · simpa only [Nat.cast_mul, Nat.cast_pow, mul_pow] using hProductSq

#print axioms scale_bounds

end Andreev.Nonprime
