import PowerTest

namespace Andreev.Signs

noncomputable def signValue {K : Type} [Field K] (x : K) : ℝ := by
  classical
  exact if x = 0 then 0 else if IsSquare x then 1 else -1

theorem sign_mul {K : Type} [Field K] [Fintype K] (hc : ringChar K ≠ 2) (x y : K) :
    signValue (x * y) = signValue x * signValue y := by
  classical
  by_cases hx : x = 0
  · simp [hx, signValue]
  by_cases hy : y = 0
  · simp [hy, signValue]
  simp only [signValue, hx, hy, mul_ne_zero hx hy, if_false,
    FiniteField.isSquare_iff hc hx, FiniteField.isSquare_iff hc hy,
    FiniteField.isSquare_iff hc (mul_ne_zero hx hy), mul_pow]
  rcases FiniteField.pow_dichotomy hc hx with hx' | hx' <;>
    rcases FiniteField.pow_dichotomy hc hy with hy' | hy' <;>
    simp [hx', hy', Ring.neg_one_ne_one_of_char_ne_two hc]

theorem sign_le {K : Type} [Field K] (x : K) : signValue x ≤ 1 := by
  unfold signValue
  split_ifs <;> norm_num

theorem sign_neg_le {K : Type} [Field K] (x : K) : -1 ≤ signValue x := by
  unfold signValue
  split_ifs <;> norm_num

end Andreev.Signs

#print axioms Andreev.Signs.sign_mul
#print axioms Andreev.Signs.sign_le
#print axioms Andreev.Signs.sign_neg_le
