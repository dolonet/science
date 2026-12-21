import CompleteDefs

namespace Andreev.Trace.Sharp

open Polynomial

private theorem scaleRootMultiplicityPow {K : Type} [Field K] {D : K[X]}
    (hD : D ≠ 0) (p : ℕ) :
    (D ^ p).rootMultiplicity 0 = p * D.rootMultiplicity 0 := by
  induction p with
  | zero =>
    rw [pow_zero, rootMultiplicity_eq_natTrailingDegree', natTrailingDegree_one, Nat.zero_mul]
  | succ p ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero p hD) hD),
      ih, Nat.succ_mul]

theorem scale {K : Type} [Field K] {p h : ℕ} {C N : K[X]}
    (hc : C ≠ 0) (hn : N ≠ 0) (hd : N.natDegree < p * C.natDegree)
    (ht : Pass p h C N) (D : K[X]) (hD : D ≠ 0) :
    D * C ≠ 0 ∧ D ^ p * N ≠ 0 ∧ (D ^ p * N).natDegree < p * (D * C).natDegree ∧
      Pass p h (D * C) (D ^ p * N) ∧
      (D ^ p * N).rootMultiplicity 0 = p * D.rootMultiplicity 0 + N.rootMultiplicity 0 ∧
      (D * C).rootMultiplicity 0 = D.rootMultiplicity 0 + C.rootMultiplicity 0 := by
  have hpD := pow_ne_zero p hD
  have hDC := mul_ne_zero hD hc
  have hDN := mul_ne_zero hpD hn
  refine ⟨hDC, hDN, ?_, ?_, ?_, rootMultiplicity_mul hDC⟩
  · rw [natDegree_mul hpD hn, natDegree_pow, natDegree_mul hD hc, Nat.mul_add]
    exact Nat.add_lt_add_left hd _
  · intro x hx
    rw [eval_mul] at hx
    have hDx : D.eval x ≠ 0 := (mul_ne_zero_iff.mp hx).1
    have hCx : C.eval x ≠ 0 := (mul_ne_zero_iff.mp hx).2
    simpa only [eval_mul, eval_pow, mul_pow, mul_div_mul_left _ _ (pow_ne_zero p hDx)]
      using ht x hCx
  · rw [rootMultiplicity_mul hDN, scaleRootMultiplicityPow hD]

end Andreev.Trace.Sharp

#print axioms Andreev.Trace.Sharp.scale
