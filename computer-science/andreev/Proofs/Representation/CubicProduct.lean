import PowerTest
import PowerMargins

open Polynomial
open scoped BigOperators

namespace Andreev.PowerTest

private theorem rootMultiplicity_pow_of_ne_zero {E : Type*} [Field E]
    {p : E[X]} (hp : p ≠ 0) (t : E) (n : ℕ) :
    (p ^ n).rootMultiplicity t = n * p.rootMultiplicity t := by
  induction n with
  | zero =>
    rw [pow_zero, zero_mul]
    simp
  | succ n ih =>
    rw [pow_succ, rootMultiplicity_mul (mul_ne_zero (pow_ne_zero n hp) hp), ih, Nat.succ_mul]

/-- A product of distinct affine factors with exponents at most two cannot
take nonzero cube values on the cubic layers unless all exponents vanish. -/
theorem cubic_product_exponents_eq_zero {I E : Type*} [Fintype I] [Field E] [Fintype E]
    (s g : I → E) (a : I → ℕ) (hs : Function.Injective s) (hg : ∀ i, g i ≠ 0)
    (ha : ∀ i, a i ≤ 2) {c d : ℕ}
    (hdiv : 3 ∣ Fintype.card E - 1) (hd : d = 3 * c) (hc : 0 < c)
    (hdegree : 2 * Fintype.card I ≤ d)
    (hsmall : (100 : ℝ) * d ≤ Real.sqrt (Fintype.card E))
    (S : Finset E) (hsize : 2 * Fintype.card E - 2 ≤ 3 * S.card)
    (hcubes : ∀ t ∈ S, ∃ v : E, v ≠ 0 ∧ (∏ i, (g i * (s i - t)) ^ a i) = v ^ 3) :
    ∀ i, a i = 0 := by
  classical
  let L : I → E[X] := fun i => C (-g i) * (X - C (s i))
  let H : E[X] := ∏ i, L i ^ a i
  have hL : ∀ i, L i ≠ 0 := fun i =>
    mul_ne_zero (C_ne_zero.mpr (neg_ne_zero.mpr (hg i))) (X_sub_C_ne_zero _)
  have hH : H ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero (a i) (hL i)
  have hLDeg (i : I) : (L i).natDegree = 1 := by
    dsimp [L]
    rw [natDegree_C_mul (neg_ne_zero.mpr (hg i)), natDegree_X_sub_C]
  have hHDeg : H.natDegree ≤ d := calc
    H.natDegree ≤ ∑ i, (L i ^ a i).natDegree :=
      natDegree_prod_le Finset.univ _
    _ = ∑ i, a i := by simp only [natDegree_pow, hLDeg, mul_one]
    _ ≤ ∑ _i : I, 2 := Finset.sum_le_sum fun i _ => ha i
    _ = 2 * Fintype.card I := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    _ ≤ d := hdegree
  have hLEval (i : I) (t : E) : (L i).eval t = g i * (s i - t) := by
    simp only [L, eval_mul, eval_C, eval_sub, eval_X]
    ring
  have hEval (U : Finset I) (t : E) :
      (∏ i ∈ U, L i ^ a i).eval t = ∏ i ∈ U, (g i * (s i - t)) ^ a i := by
    rw [eval_prod]
    exact Finset.prod_congr rfl fun i _ => by rw [eval_pow, hLEval]
  have hS : ∀ t ∈ S, ∃ v : E, v ≠ 0 ∧ H.eval t = v ^ 3 := by
    intro t ht
    simpa only [H, hEval] using hcubes t ht
  have hmargin := power_test_margin_cubic_layer (by omega : 0 < d) hsmall hsize
    (Fintype.one_lt_card : 2 ≤ Fintype.card E)
  obtain ⟨G, hG⟩ := power_of_many_values H S (by decide : 2 ≤ 3)
    hdiv hc hd hsmall hHDeg hmargin hS
  have hGNe : G ≠ 0 := by
    intro hz
    exact hH (by simp [hG, hz])

  intro i
  -- Injectivity keeps all other factors nonzero at s i.
  let U := (Finset.univ : Finset I).erase i
  let P : E[X] := ∏ j ∈ U, L j ^ a j
  have hP : P.eval (s i) ≠ 0 := by
    change (∏ j ∈ U, L j ^ a j).eval (s i) ≠ 0
    rw [hEval]
    refine Finset.prod_ne_zero_iff.mpr fun j hj => pow_ne_zero _ (mul_ne_zero (hg j) ?_)
    exact sub_ne_zero.mpr fun heq => (Finset.mem_erase.mp hj).1 (hs heq)
  have hSplit : L i ^ a i * P = H :=
    Finset.mul_prod_erase Finset.univ (fun j => L j ^ a j) (Finset.mem_univ i)
  have hLOrder : (L i).rootMultiplicity (s i) = 1 := by
    dsimp [L]
    rw [rootMultiplicity_mul (hL i), rootMultiplicity_C, rootMultiplicity_X_sub_C_self, zero_add]
  have hOrder : H.rootMultiplicity (s i) = a i := by
    rw [← hSplit, rootMultiplicity_mul (hSplit.symm ▸ hH), rootMultiplicity_eq_zero hP,
      add_zero, rootMultiplicity_pow_of_ne_zero (hL i), hLOrder, mul_one]
  rw [hG, rootMultiplicity_pow_of_ne_zero hGNe] at hOrder
  have hai := ha i
  omega

end Andreev.PowerTest

#print axioms Andreev.PowerTest.cubic_product_exponents_eq_zero
