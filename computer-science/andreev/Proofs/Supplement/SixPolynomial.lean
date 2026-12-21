import SixReadout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Definitions
import Mathlib.Algebra.Polynomial.Eval

namespace Andreev.SixCheck

open scoped BigOperators
open Polynomial

variable {K : Type*} [Field K] [CharP K 2]

/-- Evaluate one coefficient word in the chosen binary basis. -/
def sixWord (a b : K) (x : Fin 20 → ZMod 2) : K :=
  ∑ j : Fin 20, liftBit (x j) * basisBit a b j.val

private theorem liftBit_wt (r j : ℕ) :
    liftBit (wt r j) = (if r.testBit j then (1 : K) else 0) := by
  cases h : r.testBit j <;> simp [wt, h]

/-- The basis evaluation of the bits of a number is its two-word coordinate. -/
theorem sixWord_wt (a b : K) (r : ℕ) :
    sixWord a b (fun j => wt r j.val) = kval a b r := by
  have low (j : Fin 10) : (r % 1024).testBit j.val = r.testBit j.val := by
    simpa only [j.isLt, decide_True, Bool.true_and] using Nat.testBit_mod_two_pow r 10 j.val
  have high (j : Fin 10) : (r / 1024).testBit j.val = r.testBit (10 + j.val) := by
    change (r / 2 ^ 10).testBit j.val = _
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  unfold sixWord kval fval
  rw [Fin.sum_univ_add (a := 10) (b := 10)]
  simp only [← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    simp only [Fin.coe_castAdd, liftBit_wt, basisBit, j.isLt, if_true, low]
    split <;> simp
  · apply Finset.sum_congr rfl
    intro j _
    have hj : ¬ 10 + j.val < 10 := by omega
    simp only [Fin.coe_natAdd, liftBit_wt, basisBit, hj, if_false,
      Nat.add_sub_cancel_left, high]
    split <;> simp

/-- Every field element has a unique word of 20 bits. -/
theorem sixWord_bijective [Fintype K] (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) (card : Fintype.card K = 2 ^ 20) :
    Function.Bijective (sixWord a b) := by
  apply (Fintype.bijective_iff_surjective_and_card _).2
  constructor
  · intro z
    obtain ⟨r, hr⟩ := (kval_bijective a b ha hb card).2 z
    exact ⟨fun j => wt r.val j.val, (sixWord_wt a b r.val).trans hr⟩
  · rw [Fintype.card_fun, Fintype.card_fin, ZMod.card, card]

/-- Extract the coefficient with the given degree from the consecutive bit blocks. -/
def sixCoefficient (a b : K) {m : ℕ} (x : Fin (m * 20) → ZMod 2) (i : Fin m) : K :=
  sixWord a b (fun j => x (finProdFinEquiv (i, j)))

/-- Interpret consecutive binary words as coefficients, starting at degree zero. -/
noncomputable def sixPolynomial (a b : K) {m : ℕ} (x : Fin (m * 20) → ZMod 2) : K[X] :=
  ∑ i : Fin m, monomial i.val (sixCoefficient a b x i)

/-- Each coefficient is the evaluation of its block. -/
theorem sixPolynomial_coeff (a b : K) {m : ℕ} (x : Fin (m * 20) → ZMod 2) (i : Fin m) :
    (sixPolynomial a b x).coeff i.val = sixCoefficient a b x i := by
  simp [sixPolynomial, finset_sum_coeff, coeff_monomial, Fin.val_inj]

/-- The degree cap also holds when the bit vector is empty. -/
theorem sixPolynomial_degree_lt (a b : K) {m : ℕ} (x : Fin (m * 20) → ZMod 2) :
    (sixPolynomial a b x).degree < m := by
  apply (degree_lt_iff_coeff_zero _ _).2
  intro n hn
  rw [sixPolynomial, finset_sum_coeff]
  apply Finset.sum_eq_zero
  intro i _
  have hi : i.val ≠ n := ne_of_lt (i.isLt.trans_le hn)
  simp [coeff_monomial, hi]

/-- Every polynomial below the degree cap has exactly one vector of coefficient bits. -/
theorem sixPolynomial_bijective [Fintype K] (a b : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) (card : Fintype.card K = 2 ^ 20) (m : ℕ) :
    Function.Bijective (fun x : Fin (m * 20) → ZMod 2 =>
      (⟨sixPolynomial a b x, sixPolynomial_degree_lt a b x⟩ : {P : K[X] // P.degree < m})) := by
  have word := sixWord_bijective a b ha hb card
  constructor
  · intro x y h
    have hp : sixPolynomial a b x = sixPolynomial a b y := congrArg Subtype.val h
    funext j
    obtain ⟨⟨i, k⟩, rfl⟩ := finProdFinEquiv.surjective j
    have hc := congrArg (fun P : K[X] => P.coeff i.val) hp
    dsimp only at hc
    rw [sixPolynomial_coeff, sixPolynomial_coeff] at hc
    exact congrFun (word.1 hc) k
  · intro P
    choose bits hbits using fun i : Fin m => word.2 (P.val.coeff i.val)
    let x (j : Fin (m * 20)) : ZMod 2 :=
      let ij := finProdFinEquiv.symm j
      bits ij.1 ij.2
    refine ⟨x, Subtype.ext (Polynomial.ext fun n => ?_)⟩
    by_cases hn : n < m
    · let i : Fin m := ⟨n, hn⟩
      change (sixPolynomial a b x).coeff i.val = P.val.coeff i.val
      rw [sixPolynomial_coeff]
      simpa only [sixCoefficient, x, Equiv.symm_apply_apply] using hbits i
    · have hmn := Nat.le_of_not_gt hn
      rw [(degree_lt_iff_coeff_zero _ _).1 (sixPolynomial_degree_lt a b x) n hmn,
        (degree_lt_iff_coeff_zero _ _).1 P.property n hmn]

/-- Evaluation as a sum over the original flat bit addresses. -/
theorem sixPolynomial_eval (a b : K) {m : ℕ} (x : Fin (m * 20) → ZMod 2) (z : K) :
    (sixPolynomial a b x).eval z =
      ∑ j : Fin (m * 20), liftBit (x j) * (z ^ (j.val / 20) * basisBit a b (j.val % 20)) := by
  simp only [sixPolynomial, eval_finset_sum, eval_monomial, sixCoefficient, sixWord, Finset.sum_mul]
  let term (ij : Fin m × Fin 20) :=
    liftBit (x (finProdFinEquiv ij)) * basisBit a b ij.2.val * z ^ ij.1.val
  change (∑ i : Fin m, ∑ j : Fin 20, term (i, j)) = _
  rw [← Fintype.sum_prod_type (f := term)]
  apply Fintype.sum_equiv finProdFinEquiv
  intro ij
  simp only [term, finProdFinEquiv_apply_val, Nat.add_mul_div_left _ _ (by decide : 0 < 20),
    Nat.div_eq_of_lt ij.2.isLt, zero_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ij.2.isLt]
  ac_rfl

end Andreev.SixCheck

#print axioms Andreev.SixCheck.sixWord_wt
#print axioms Andreev.SixCheck.sixWord_bijective
#print axioms Andreev.SixCheck.sixPolynomial_coeff
#print axioms Andreev.SixCheck.sixPolynomial_degree_lt
#print axioms Andreev.SixCheck.sixPolynomial_bijective
#print axioms Andreev.SixCheck.sixPolynomial_eval
