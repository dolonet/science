import CubicFactors
import PowerDescent

/-! The conjugate pairs of a cubic factor basis in the nonsplit case. -/

open Polynomial
open scoped BigOperators

namespace Andreev.PowerDescent

variable {K E : Type*} [Field K] [Field E] [Fintype K]

/-- Every polynomial fixed by the base-field Frobenius has a base-field preimage. -/
theorem exists_polynomial_preimage_of_map_eq (ι : K →+* E) {q : ℕ}
    (hK : Fintype.card K = q) (σ : E →+* E) (hσ : ∀ x, σ x = x ^ q)
    {P : E[X]} (hP : P.map σ = P) : ∃ Q : K[X], Q.map ι = P := by
  refine (RingHom.mem_range (f := mapRingHom ι)).mp ?_
  apply (Polynomial.mem_map_range ι).mpr
  intro n
  apply RingHom.mem_range.mpr
  apply exists_preimage_of_pow_card_eq ι
  have hn := congrArg (fun p : E[X] => p.coeff n) hP
  simpa only [coeff_map, hσ, hK] using hn

#print axioms exists_polynomial_preimage_of_map_eq

end Andreev.PowerDescent

namespace Andreev.CubicFiber.FactorBasis

variable {E T : Type*} [Field E] [Fintype T]
variable {y : T → E} {e : T} {V : Submodule (ZMod 3) (T → ZMod 3)}
variable {χ : Eˣ →* Multiplicative (ZMod 3)}
variable (B : FactorBasis y e V χ) (σ : E →+* E)

/-- Index the original cubic and its conjugate by false and true, respectively. -/
noncomputable def conjugateFactor : Fin B.n × Bool → E[X]
  | (j, false) => B.H j
  | (j, true) => (B.H j).map σ

@[simp] theorem conjugateFactor_false (j : Fin B.n) :
    B.conjugateFactor σ (j, false) = B.H j := rfl

@[simp] theorem conjugateFactor_true (j : Fin B.n) :
    B.conjugateFactor σ (j, true) = (B.H j).map σ := rfl

/-- The product containing both members of each conjugate pair. -/
noncomputable def conjugateProduct : E[X] := ∏ i : Fin B.n × Bool, B.conjugateFactor σ i

private theorem map_map_eq_self [Fintype E] {q : ℕ} (hE : Fintype.card E = q ^ 2)
    (hσ : ∀ x, σ x = x ^ q) (P : E[X]) : (P.map σ).map σ = P := by
  ext n
  rw [coeff_map, coeff_map, hσ (σ _), hσ _, ← pow_mul, ← pow_two, ← hE, FiniteField.pow_card]

theorem conjugateFactor_degree (i : Fin B.n × Bool) :
    (B.conjugateFactor σ i).degree = 3 := by
  rcases i with ⟨j, b⟩
  cases b
  · exact B.degree j
  · rw [conjugateFactor_true, degree_map, B.degree]

theorem conjugateFactor_anchor (he : σ (y e) = y e) (i : Fin B.n × Bool) :
    (B.conjugateFactor σ i).eval (y e) = 1 := by
  rcases i with ⟨j, b⟩
  cases b
  · exact B.anchor j
  · rw [conjugateFactor_true, eval_map, ← he, eval₂_hom, B.anchor, map_one]

section Nonsplit

variable [Fintype E] {q : ℕ}
variable (hE : Fintype.card E = q ^ 2) (hσ : ∀ x, σ x = x ^ q)

theorem conjugateFactor_map (i : Fin B.n × Bool) :
    (B.conjugateFactor σ i).map σ = B.conjugateFactor σ (i.1, !i.2) := by
  rcases i with ⟨j, b⟩
  cases b
  · rfl
  · exact map_map_eq_self σ hE hσ (B.H j)

theorem conjugateFactor_irreducible (i : Fin B.n × Bool) :
    Irreducible (B.conjugateFactor σ i) := by
  rcases i with ⟨j, b⟩
  cases b
  · exact B.irred j
  · rw [conjugateFactor_true]
    refine ⟨?_, ?_⟩
    · intro hu
      have hh := IsUnit.map (mapRingHom σ) hu
      exact (B.irred j).not_unit (map_map_eq_self σ hE hσ (B.H j) ▸ hh)
    · intro f g hfg
      have hh := congrArg (Polynomial.map σ) hfg
      rw [map_map_eq_self σ hE hσ, Polynomial.map_mul] at hh
      rcases (B.irred j).isUnit_or_isUnit hh with hf | hg
      · exact Or.inl (map_map_eq_self σ hE hσ f ▸ IsUnit.map (mapRingHom σ) hf)
      · exact Or.inr (map_map_eq_self σ hE hσ g ▸ IsUnit.map (mapRingHom σ) hg)

theorem conjugateFactor_separate (hq : q % 3 = 2) (hy : ∀ t, σ (y t) = y t)
    {i k : Fin B.n × Bool} (h : Associated (B.conjugateFactor σ i) (B.conjugateFactor σ k)) :
    i = k := by
  rcases i with ⟨i, b⟩
  rcases k with ⟨k, c⟩
  cases b <;> cases c
  · exact congrArg (fun j => (j, false)) (B.separate i k h)
  · exact (B.separate_map hq σ hσ hy i k h).elim
  · exact (B.separate_map hq σ hσ hy k i h.symm).elim
  · obtain ⟨u, hu⟩ := h
    change (B.H i).map σ * ↑u = (B.H k).map σ at hu
    have hh := congrArg (Polynomial.map σ) hu
    rw [Polynomial.map_mul, map_map_eq_self σ hE hσ, map_map_eq_self σ hE hσ] at hh
    exact congrArg (fun j => (j, true))
      (B.separate i k ⟨Units.map (mapRingHom σ).toMonoidHom u, hh⟩)

theorem conjugateProduct_map : (B.conjugateProduct σ).map σ = B.conjugateProduct σ := by
  let flip := (Equiv.refl (Fin B.n)).prodCongr
    ({ toFun := Bool.not, invFun := Bool.not, left_inv := Bool.not_not,
        right_inv := Bool.not_not } : Bool ≃ Bool)
  unfold conjugateProduct
  change (mapRingHom σ) (∏ i : Fin B.n × Bool, B.conjugateFactor σ i) = _
  rw [map_prod]
  exact Fintype.prod_equiv flip _ _ (B.conjugateFactor_map σ hE hσ)

theorem conjugateProduct_natDegree : (B.conjugateProduct σ).natDegree = 6 * B.n := by
  rw [conjugateProduct, natDegree_prod _ _
    (fun i _ => (B.conjugateFactor_irreducible σ hE hσ i).ne_zero)]
  have hdeg (i : Fin B.n × Bool) :
      (B.conjugateFactor σ i).natDegree = 3 :=
    natDegree_eq_of_degree_eq_some (B.conjugateFactor_degree σ i)
  simp [hdeg, Fintype.card_prod, Nat.mul_comm, Nat.mul_left_comm, Nat.mul_assoc]

theorem conjugateProduct_eval_ne_zero (x : E) : (B.conjugateProduct σ).eval x ≠ 0 := by
  rw [conjugateProduct, eval_prod]
  apply Finset.prod_ne_zero_iff.mpr
  intro i _ hroot
  have hi := degree_eq_one_of_irreducible_of_root
    (B.conjugateFactor_irreducible σ hE hσ i) hroot
  rw [B.conjugateFactor_degree σ i] at hi
  exact (by decide : (3 : WithBot ℕ) ≠ 1) hi

end Nonsplit

#print axioms conjugateFactor_false
#print axioms conjugateFactor_true
#print axioms conjugateFactor_degree
#print axioms conjugateFactor_anchor
#print axioms conjugateFactor_map
#print axioms conjugateFactor_irreducible
#print axioms conjugateFactor_separate
#print axioms conjugateProduct_map
#print axioms conjugateProduct_natDegree
#print axioms conjugateProduct_eval_ne_zero

end Andreev.CubicFiber.FactorBasis
