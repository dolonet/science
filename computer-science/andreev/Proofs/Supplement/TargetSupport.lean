import Andreev.Joint

namespace Andreev.Cost

open scoped Classical
open MvPolynomial

/-- The exponent vector of the monomial encoding a Boolean assignment. -/
noncomputable def targetExponent {I : Type} [Fintype I] (x : I → Bool) : I × Bool →₀ ℕ :=
  ∑ i, Finsupp.single (i, x i) 1

private theorem targetExponent_apply {I : Type} [Fintype I] (x : I → Bool) (i : I) (b : Bool) :
    targetExponent x (i, b) = if x i = b then 1 else 0 := by
  unfold targetExponent
  change (Finsupp.applyAddHom (M := ℕ) (i, b)) (∑ j, Finsupp.single (j, x j) 1) = _
  rw [map_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [Finsupp.single_apply]
  · intro j _ hj
    simp [Finsupp.single_apply, hj]

private theorem targetExponent_injective {I : Type} [Fintype I] :
    Function.Injective (targetExponent (I := I)) := by
  intro x y h
  funext i
  have hi := congrArg (fun e : I × Bool →₀ ℕ => e (i, x i)) h
  simp only [targetExponent_apply, if_pos rfl] at hi
  by_contra hxy
  rw [if_neg (Ne.symm hxy)] at hi
  exact Nat.one_ne_zero hi

private theorem prod_X_eq_target_monomial {R I : Type} [CommSemiring R] [Fintype I]
    (x : I → Bool) :
    (∏ i, (X (i, x i) : MvPolynomial (I × Bool) R)) = monomial (targetExponent x) 1 := by
  unfold targetExponent
  induction (Finset.univ : Finset I) using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, monomial_single_add, pow_one]

/-- Every accepted assignment contributes a coefficient of one in its own monomial. -/
theorem target_coeff_one {R I : Type} [CommSemiring R] [Fintype I]
    (p : (I → Bool) → Prop) [Fintype {x // p x}] (x : {x // p x}) :
    coeff (targetExponent x.val)
      (∑ y : {x // p x}, ∏ i, (X (i, y.val i) : MvPolynomial (I × Bool) R)) = 1 := by
  simp only [coeff_sum, prod_X_eq_target_monomial, coeff_monomial]
  rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)]
  · simp
  · intro y _ hy
    refine if_neg ?_
    intro h
    exact hy (Subtype.ext (targetExponent_injective h))

theorem target_support {R I J : Type} [Field R] [Fintype I] [Fintype J] (p : (I → Bool) → Prop)
    [Fintype {x // p x}] (a : J ↪ {x // p x}) :
    Fintype.card J ≤ (∑ x : {x // p x}, ∏ i, (X (i, x.val i) : MvPolynomial (I × Bool) R)).support.card := by
  let S := (∑ x : {x // p x}, ∏ i, (X (i, x.val i) : MvPolynomial (I × Bool) R)).support
  let f : J → {e // e ∈ S} := fun j =>
    ⟨targetExponent (a j).val, mem_support_iff.mpr (by rw [target_coeff_one]; exact one_ne_zero)⟩
  rw [← Fintype.card_coe S]
  apply Fintype.card_le_of_injective f
  intro j k h
  exact a.injective (Subtype.ext (targetExponent_injective (congrArg Subtype.val h)))

end Andreev.Cost

#print axioms Andreev.Cost.target_coeff_one
#print axioms Andreev.Cost.target_support
