import Mathlib.Algebra.Polynomial.Expand

/-!
# Power substitution in two independent variables

In `Polynomial (Polynomial R)` the outer variable is X and the inner variable is T.
A bound on the outer natural degree is a bound only on the X-exponents.
-/

open Polynomial
open scoped BigOperators

namespace Andreev.PowerTest

variable {R : Type*}

section CommSemiring

variable [CommSemiring R]

/-- The homomorphism fixing X and replacing T by X ^ Q. -/
noncomputable def substPower (Q : ℕ) : Polynomial (Polynomial R) →+* Polynomial R :=
  eval₂RingHom (expand R Q).toRingHom X

@[simp] theorem substPower_X (Q : ℕ) :
    substPower (R := R) Q X = X := by
  simp [substPower]

@[simp] theorem substPower_C (Q : ℕ) (H : Polynomial R) :
    substPower Q (C H) = expand R Q H := by
  simp [substPower]

/-- Under the X-degree bound the coefficient at the encoded exponent
recovers one particular bivariate coefficient. -/
theorem coeff_substPower {Q i : ℕ} (j : ℕ) {P : Polynomial (Polynomial R)}
    (hP : P.natDegree < Q) (hi : i < Q) :
    (substPower Q P).coeff (j * Q + i) = (P.coeff i).coeff j := by
  have hQ : 0 < Q := (Nat.zero_le i).trans_lt hi
  change (P.eval₂ (expand R Q).toRingHom X).coeff _ = _
  rw [eval₂_eq_sum_range' _ hP, finset_sum_coeff, Finset.sum_eq_single i]
  · rw [coeff_mul_X_pow]
    exact coeff_expand_mul hQ _ _
  · intro k hk hki
    have hkQ : k < Q := Finset.mem_range.mp hk
    rw [coeff_mul_X_pow']
    split_ifs with hle <;> try rfl
    change (expand R Q (P.coeff k)).coeff (j * Q + i - k) = 0
    rw [coeff_expand hQ, if_neg]
    intro hdiv
    obtain ⟨l, hl⟩ := hdiv
    have he : j * Q + i = l * Q + k := by
      rw [mul_comm l, ← hl, Nat.sub_add_cancel hle]
    have hmod : (j * Q + i) % Q = (l * Q + k) % Q := congrArg (· % Q) he
    rw [Nat.mul_add_mod_of_lt hi, Nat.mul_add_mod_of_lt hkQ] at hmod
    exact hki hmod.symm
  · intro h
    exact (h (Finset.mem_range.mpr hi)).elim

/-- Substitution is injective on the strip of X-degree strictly below Q. -/
theorem substPower_inj {Q : ℕ} {P S : Polynomial (Polynomial R)}
    (hP : P.natDegree < Q) (hS : S.natDegree < Q)
    (h : substPower Q P = substPower Q S) : P = S := by
  apply Polynomial.ext
  intro i
  by_cases hi : i < Q
  · apply Polynomial.ext
    intro j
    rw [← coeff_substPower j hP hi, ← coeff_substPower j hS hi, h]
  · have hQi : Q ≤ i := Nat.le_of_not_gt hi
    rw [coeff_eq_zero_of_natDegree_lt (hP.trans_le hQi),
      coeff_eq_zero_of_natDegree_lt (hS.trans_le hQi)]

end CommSemiring

/-- The strict bound is sharp. The relation X ^ Q - T has X-degree Q and
specializes to zero, while its X ^ Q coefficient is 1. -/
theorem substPower_boundary [CommRing R] [Nontrivial R] {Q : ℕ} (hQ : 0 < Q) :
    ∃ P : Polynomial (Polynomial R), P.natDegree = Q ∧ P ≠ 0 ∧ substPower Q P = 0 := by
  let P : Polynomial (Polynomial R) := X ^ Q - C X
  have hc : P.coeff Q = 1 := by
    change ((X ^ Q : Polynomial (Polynomial R)) - C (X : Polynomial R)).coeff Q = 1
    rw [coeff_sub, coeff_X_pow_self,
      coeff_eq_zero_of_natDegree_lt (by rwa [natDegree_C]), sub_zero]
  have hc0 : P.coeff Q ≠ 0 := hc.symm ▸ one_ne_zero
  refine ⟨P, le_antisymm ?_ (le_natDegree_of_ne_zero hc0), ?_, ?_⟩
  · exact (natDegree_sub_le _ _).trans (by simp [natDegree_X_pow])
  · intro h
    exact hc0 (by rw [h, coeff_zero])
  · simp [P, expand_X]

end Andreev.PowerTest

#print axioms Andreev.PowerTest.coeff_substPower
#print axioms Andreev.PowerTest.substPower_inj
#print axioms Andreev.PowerTest.substPower_boundary
