import PowerJets
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.RingTheory.Localization.FractionRing

open scoped BigOperators
open Polynomial

namespace Andreev.PowerJets

variable {K : Type*} [CommSemiring K]

/-- View the input as a polynomial in the outer variable X with coefficients
in K[T]. Substitute X + z for the outer variable and X for the inner variable.
The result is a polynomial in z over K[X]. -/
noncomputable def diagonalShift : Polynomial (Polynomial K) →+* Polynomial (Polynomial K) :=
  eval₂RingHom C (X + C X)

/-- The polynomial H(X + z), with outer variable z and inner variable X. -/
noncomputable def shiftPolynomial (H : Polynomial K) : Polynomial (Polynomial K) :=
  diagonalShift (H.map C)

@[simp] theorem diagonalShift_C (u : Polynomial K) :
    diagonalShift (C u) = C u := by
  simp [diagonalShift]

@[simp] theorem diagonalShift_monomial (j : ℕ) (u : Polynomial K) :
    diagonalShift (monomial j u) = C u * (X + C X) ^ j := by
  simp [diagonalShift, eval₂_monomial]

private theorem coeff_shiftBase_natDegree (i : ℕ) :
    (((X : Polynomial (Polynomial K)) + C X).coeff i).natDegree ≤ 1 := by
  cases i with
  | zero => simpa [coeff_add, coeff_X, coeff_C] using (natDegree_X_le : (X : Polynomial K).natDegree ≤ 1)
  | succ i =>
    rw [coeff_add, coeff_X, coeff_C]
    simp only [Nat.succ_ne_zero, if_false, add_zero]
    split_ifs <;> simp

private theorem coeff_shiftBase_pow_natDegree (j i : ℕ) :
    ((((X : Polynomial (Polynomial K)) + C X) ^ j).coeff i).natDegree ≤ j := by
  induction j generalizing i with
  | zero =>
    rw [pow_zero, coeff_one]
    split_ifs <;> simp
  | succ j ih =>
    rw [pow_succ, coeff_mul]
    exact natDegree_sum_le_of_forall_le _ _
      (fun jk _ => natDegree_mul_le_of_le (ih jk.1) (coeff_shiftBase_natDegree jk.2))

theorem diagonalShift_coeff_natDegree_le (P : Polynomial (Polynomial K)) {dx dt : ℕ}
    (hx : P.natDegree ≤ dx) (ht : ∀ j, (P.coeff j).natDegree ≤ dt) (i : ℕ) :
    ((diagonalShift P).coeff i).natDegree ≤ dx + dt := by
  rw [diagonalShift, coe_eval₂RingHom, eval₂_eq_sum_range, finset_sum_coeff]
  apply natDegree_sum_le_of_forall_le
  intro j hj
  rw [coeff_C_mul]
  have hj' : j ≤ dx := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hx
  exact Nat.add_comm dt dx ▸ natDegree_mul_le_of_le (ht j)
    ((coeff_shiftBase_pow_natDegree j i).trans hj')

@[simp] theorem shiftPolynomial_coeff_zero (H : Polynomial K) :
    (shiftPolynomial H).coeff 0 = H := by
  change constantCoeff ((H.map C).eval₂ C (X + C X)) = H
  rw [hom_eval₂, eval₂_map]
  have hf : ((constantCoeff : Polynomial (Polynomial K) →+* Polynomial K).comp C).comp C
      = (C : K →+* Polynomial K) := by
    ext a
    simp
  have hx : constantCoeff ((X : Polynomial (Polynomial K)) + C X) = X := by simp
  rw [hf, hx, eval₂_C_X]

theorem shiftPolynomial_coeff_natDegree_le (H : Polynomial K) (i : ℕ) :
    ((shiftPolynomial H).coeff i).natDegree ≤ H.natDegree := by
  rw [← Nat.add_zero H.natDegree]
  exact diagonalShift_coeff_natDegree_le (H.map C) (natDegree_map_le _ _)
    (fun j => by simp [coeff_map]) i

section FractionRing

variable {F : Type*} [Field F]

local notation "R" => Polynomial F
local notation "L" => FractionRing (Polynomial F)

/-- The polynomial in z displayed on the left of the manuscript's
congruence, over the fraction field in X. -/
noncomputable def powerJet (A B : Polynomial R) (H : R) (n : ℕ) : Polynomial L :=
  (diagonalShift A).map (algebraMap R L) +
    (diagonalShift B).map (algebraMap R L) *
      (((shiftPolynomial H).map (algebraMap R L)) * C ((algebraMap R L H)⁻¹)) ^ n

theorem powerJet_add (A B A' B' : Polynomial R) (H : R) (n : ℕ) :
    powerJet (A + A') (B + B') H n = powerJet A B H n + powerJet A' B' H n := by
  simp only [powerJet, map_add, Polynomial.map_add, add_mul]
  ac_rfl

theorem powerJet_C_mul (A B : Polynomial R) (H : R) (n : ℕ) (s : F) :
    powerJet (C (C s) * A) (C (C s) * B) H n =
      C (algebraMap R L (C s)) * powerJet A B H n := by
  simp only [powerJet, map_mul, diagonalShift_C, Polynomial.map_mul, map_C, mul_add, mul_assoc]

/-- The unique polynomial representatives of the cleared coefficients respect
linear combinations in the pair of input polynomials. -/
theorem powerJet_cleared_linearCombination (A B A' B' : Polynomial R)
    (H U V : R) (n i : ℕ) (s : F)
    (hU : algebraMap R L H ^ i * (powerJet A B H n).coeff i = algebraMap R L U)
    (hV : algebraMap R L H ^ i * (powerJet A' B' H n).coeff i = algebraMap R L V) :
    algebraMap R L H ^ i *
        (powerJet (C (C s) * A + A') (C (C s) * B + B') H n).coeff i =
      algebraMap R L (C s * U + V) := by
  rw [powerJet_add, powerJet_C_mul, coeff_add, coeff_C_mul, mul_add, map_add, map_mul,
    mul_left_comm (algebraMap R L H ^ i) (algebraMap R L (C s)), hU, hV]

/-- A cleared representative of degree below N gives N scalar equations
equivalent to vanishing of the original rational coefficient. -/
theorem powerJet_coeff_eq_zero_iff (A B : Polynomial R) (H U : R) (n i N : ℕ)
    (hH : H ≠ 0) (hdeg : U.natDegree < N)
    (hU : algebraMap R L H ^ i * (powerJet A B H n).coeff i = algebraMap R L U) :
    (powerJet A B H n).coeff i = 0 ↔ ∀ j < N, U.coeff j = 0 := by
  have he : algebraMap R L H ≠ 0 :=
    fun e => hH (IsFractionRing.injective R L (by simpa using e))
  constructor
  · intro h j _
    have hz : U = 0 := IsFractionRing.injective R L (by simpa [h] using hU.symm)
    simp [hz]
  · intro h
    have hz : U = 0 := by
      ext j
      rw [coeff_zero]
      by_cases hj : j < N
      · exact h j hj
      · exact coeff_eq_zero_of_natDegree_lt (hdeg.trans_le (Nat.le_of_not_gt hj))
    have hm : algebraMap R L H ^ i * (powerJet A B H n).coeff i = 0 := by
      simpa [hz] using hU
    exact (mul_eq_zero.mp hm).resolve_left (pow_ne_zero _ he)

/-- After multiplication by H^i the order-i coefficient of the jet is a
polynomial, with at most i*d added to the sum of the two degree bounds. -/
theorem powerJet_clearsWithDegree (A B : Polynomial R) (H : R) (n : ℕ)
    {dx dt d : ℕ} (hH : H ≠ 0) (hd : H.natDegree ≤ d)
    (hAx : A.natDegree ≤ dx) (hBx : B.natDegree ≤ dx)
    (hAt : ∀ j, (A.coeff j).natDegree ≤ dt) (hBt : ∀ j, (B.coeff j).natDegree ≤ dt) :
    ClearsWithDegree (algebraMap R L) H (dx + dt) d (powerJet A B H n) := by
  have hn := normalized_clearsWithDegree (algebraMap R L) H (shiftPolynomial H)
    (fun e => hH (IsFractionRing.injective R L (by simpa using e)))
    (shiftPolynomial_coeff_zero H) hd
    (fun j => (shiftPolynomial_coeff_natDegree_le H j).trans hd)
  have hA := ClearsWithDegree.of_polynomial (embed := algebraMap R L) hd
    (diagonalShift_coeff_natDegree_le A hAx hAt)
  have hB := ClearsWithDegree.of_polynomial (embed := algebraMap R L) hd
    (diagonalShift_coeff_natDegree_le B hBx hBt)
  exact hA.add (by simpa only [Nat.add_zero] using hB.mul (hn.pow n))

/-- The cutoffs in the manuscript give the per-order bound
b + m/2 + c + i*d on the number of coefficient equations. In fact the degree
is strictly below that bound, with one degree to spare. -/
theorem powerJet_manuscript_degree (A B : Polynomial R) (H : R)
    {n b m c d i : ℕ} (hH : H ≠ 0) (hd : H.natDegree ≤ d)
    (hAx : A.natDegree < b) (hBx : B.natDegree < b)
    (hAt : ∀ j, (A.coeff j).natDegree < m / 2 + c)
    (hBt : ∀ j, (B.coeff j).natDegree < m / 2) :
    ∃ U : R, algebraMap R L H ^ i * (powerJet A B H n).coeff i = algebraMap R L U ∧
      U.natDegree < b + m / 2 + c + i * d := by
  have hT (j : ℕ) : (B.coeff j).natDegree ≤ m / 2 + c - 1 := by
    have := hBt j
    omega
  obtain ⟨U, hU, dU⟩ :=
    powerJet_clearsWithDegree A B H n (dx := b - 1) (dt := m / 2 + c - 1) hH hd
      (by omega) (by omega) (fun j => by have := hAt j; omega) hT i
  have := hAt 0
  exact ⟨U, hU, by omega⟩

-- Omitting the factor H fails already at order one for H = X, A = 0, B = 1.
theorem powerJet_uncleared_control :
    ¬ ∃ U : R, (powerJet (0 : Polynomial R) 1 (X : R) 1).coeff 1 = algebraMap R L U := by
  have he : algebraMap R L (X : R) ≠ 0 :=
    fun e => X_ne_zero (IsFractionRing.injective R L (by simpa using e))
  have h1 : (powerJet (0 : Polynomial R) 1 (X : R) 1).coeff 1 =
      (algebraMap R L (X : R))⁻¹ := by
    simp [powerJet, shiftPolynomial, diagonalShift, coeff_add, coeff_map]
  rintro ⟨U, hU⟩
  have hmul : algebraMap R L (X * U) = algebraMap R L 1 := by
    rw [map_mul, ← hU, h1, map_one]
    simp [he]
  have hpoly : X * U = 1 := IsFractionRing.injective R L hmul
  have h := congrArg (fun p : R => p.coeff 0) hpoly
  simp at h

#print axioms diagonalShift_coeff_natDegree_le
#print axioms powerJet_cleared_linearCombination
#print axioms powerJet_coeff_eq_zero_iff
#print axioms powerJet_uncleared_control
#print axioms powerJet_clearsWithDegree
#print axioms powerJet_manuscript_degree

end FractionRing

/-- Sum the bounds on the lengths of the first m blocks of coefficient
equations in the power test. -/
theorem powerJet_equation_count (len : ℕ → ℕ) (m b c d : ℕ)
    (hlen : ∀ i < m, len i ≤ b + m / 2 + c + i * d) :
    ∑ i ∈ Finset.range m, len i ≤ m * (b + m / 2 + c) + d * m.choose 2 := by
  calc
    ∑ i ∈ Finset.range m, len i ≤ ∑ i ∈ Finset.range m, (b + m / 2 + c + i * d) :=
      Finset.sum_le_sum (fun i hi => hlen i (Finset.mem_range.mp hi))
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_range_id]
      simp [Nat.choose_two_right, Nat.mul_comm]

#print axioms powerJet_equation_count

end Andreev.PowerJets
