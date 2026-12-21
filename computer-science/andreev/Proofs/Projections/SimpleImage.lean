import SimpleWeights

namespace Andreev.Direct

open Andreev.Projection

attribute [local instance] boundedPolynomialFintype

theorem simple_image {K V I : Type} [Field K] [Fintype K] [Fintype I] (R : Type) [Field R] (k : ℕ)
    (S : K → Set K) (m : K → K → Option V)
    (e : I ≃ {U : BoundedPolynomial K k // ∀ a, U.val.eval a ∈ S a}) :
    SimpleProjection R (nisanWigderson K R k)
      (∑ i, ∏ a, simpleWeight R (m a ((e i).val.val.eval a))) := by
  classical
  refine ⟨simpleCell R S m, simple_cell R S m, ?_⟩
  simp only [nisanWigderson, map_sum, map_prod, MvPolynomial.eval₂Hom_X']
  let word : I → BoundedPolynomial K k := fun i => (e i).val
  have hword : Function.Injective word := Subtype.val_injective.comp e.injective
  symm
  refine Fintype.sum_of_injective word hword _ _ ?_ ?_
  · intro U hU
    have hbad : ¬ ∀ a, U.val.eval a ∈ S a := by
      intro h
      exact hU ⟨e.symm ⟨U, h⟩, congrArg Subtype.val (e.apply_symm_apply ⟨U, h⟩)⟩
    obtain ⟨a, ha⟩ := not_forall.mp hbad
    exact Finset.prod_eq_zero (Finset.mem_univ a) (by simp [simpleCell, ha])
  · intro i
    apply Finset.prod_congr rfl
    intro a _
    simp [simpleCell, word, (e i).property a]

#print axioms Andreev.Direct.simple_image

end Andreev.Direct
