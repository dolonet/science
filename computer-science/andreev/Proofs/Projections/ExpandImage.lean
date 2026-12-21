import CellFactor

namespace Andreev.Cuts

open Andreev.Projection MvPolynomial

attribute [local instance] boundedPolynomialFintype

variable {K F X : Type} [Field K] [Fintype K] [Field F]

private theorem prod_asPoly (S : Finset K) (f : K → Factor F X) :
    (∏ i ∈ S, asPoly (f i)) = monomial (amount S f) (∏ i ∈ S, scalar (f i)) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [amount]
  | @insert i S hi ih =>
    simp only [amount, Finset.prod_insert hi, Finset.sum_insert hi] at ih ⊢
    rw [factor_eq (f i), ih, monomial_mul]

theorem imageNW_eq (k : ℕ) (u : K × K → Factor F X) :
    imageNW k u =
      ∑ p : BoundedPolynomial K k,
        monomial (amount Finset.univ (fun i => u (i, p.val.eval i)))
          (∏ i, scalar (u (i, p.val.eval i))) := by
  simp only [imageNW, nisanWigderson, map_sum, map_prod, eval₂Hom_X']
  exact Finset.sum_congr rfl fun p _ => prod_asPoly Finset.univ (fun i => u (i, p.val.eval i))

theorem support_image (k : ℕ) (u : K × K → Factor F X) (a : X →₀ ℕ)
    (ha : a ∈ (imageNW k u).support) :
    ∃ p : BoundedPolynomial K k, amount Finset.univ (fun i => u (i, p.val.eval i)) = a := by
  classical
  rw [mem_support_iff, imageNW_eq, coeff_sum] at ha
  by_contra h
  apply ha
  apply Finset.sum_eq_zero
  intro p _
  have hp := not_exists.mp h p
  simp [coeff_monomial, hp, Ne.symm hp]

#print axioms Andreev.Cuts.imageNW_eq
#print axioms Andreev.Cuts.support_image

end Andreev.Cuts
