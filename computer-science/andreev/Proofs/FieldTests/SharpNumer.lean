import CompleteDefs

namespace Andreev.Trace.Sharp

open Polynomial

theorem numerator {K : Type} [Field K] {p c n m : ℕ} (hnm : n ≤ m) (hm : m < p * c)
    {a b : K} (hab : b ≠ a) (hb : b ≠ 0) :
    let N := C b * X ^ n - C a * X ^ m
    N ≠ 0 ∧ N.rootMultiplicity 0 = n ∧ N.natDegree < p * c := by
  let Q : K[X] := C b - C a * X ^ (m - n)
  have hroot : ¬ IsRoot Q 0 := by
    change Q.eval 0 ≠ 0
    by_cases h : m - n = 0
    · simpa [Q, h] using sub_ne_zero.mpr hab
    · simpa [Q, zero_pow h] using hb
  have hQ : Q ≠ 0 := by
    intro h
    exact hroot (by simp [h, IsRoot])
  have hfactor : Q * X ^ n = C b * X ^ n - C a * X ^ m := by
    dsimp only [Q]
    rw [sub_mul, mul_assoc, ← pow_add, Nat.sub_add_cancel hnm]
  have hN : C b * X ^ n - C a * X ^ m ≠ 0 := by
    rw [← hfactor]
    exact mul_ne_zero hQ (pow_ne_zero _ X_ne_zero)
  refine ⟨hN, ?_, ?_⟩
  · rw [← hfactor, rootMultiplicity_mul (hfactor.symm ▸ hN), rootMultiplicity_eq_zero hroot,
      zero_add, rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_X_pow]
  · have hdeg (x : K) (i : ℕ) : (C x * X ^ i).natDegree ≤ i :=
      (natDegree_C_mul_le _ _).trans (natDegree_X_pow _).le
    have hbound : (C b * X ^ n - C a * X ^ m).natDegree ≤ m := by
      simpa only [max_self] using natDegree_sub_le_of_le ((hdeg b n).trans hnm) (hdeg a m)
    exact hbound.trans_lt hm

end Andreev.Trace.Sharp

#print axioms Andreev.Trace.Sharp.numerator
