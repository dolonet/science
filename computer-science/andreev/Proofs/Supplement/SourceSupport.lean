import HCChain

namespace Andreev.Cost

open Andreev.Projection DG29.NW MvPolynomial
open scoped BigOperators

private theorem product_monomial {I J R : Type} [CommSemiring R]
    (s : Finset I) (f : I → MvPolynomial J R)
    (hf : ∀ i ∈ s, ∃ d c, f i = monomial d c) :
    ∃ d c, (∏ i ∈ s, f i) = monomial d c := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, 1, by simp⟩
  | @insert i s hi ih =>
    obtain ⟨d, c, hd⟩ := hf i (Finset.mem_insert_self i s)
    obtain ⟨e, b, he⟩ := ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
    exact ⟨d + e, c * b, by rw [Finset.prod_insert hi, hd, he, monomial_mul]⟩

/-- Each source summand can contribute at most one exponent to the support. -/
theorem source_support {K R J : Type} [Field K] [Fintype K] [Field R] {k : ℕ}
    (g : MvPolynomial J R) (h : IsProjection (nisanWigderson K R k) g) :
    g.support.card ≤ Fintype.card K ^ (k + 1) := by
  classical
  letI : Fintype (BoundedPolynomial K k) := boundedPolynomialFintype k
  obtain ⟨σ, hσ, rfl⟩ := h
  simp only [nisanWigderson, map_sum, map_prod, eval₂Hom_X']
  have mono (p : BoundedPolynomial K k) :
      ∃ d c, (∏ a : K, σ (a, p.val.eval a)) = monomial d c := by
    apply product_monomial
    intro a _
    rcases hσ (a, p.val.eval a) with ⟨c, hc⟩ | ⟨j, hj⟩
    · exact ⟨0, c, hc⟩
    · exact ⟨Finsupp.single j 1, 1, hj⟩
  choose d c hd using mono
  calc
    _ ≤ (Finset.univ.image d).card := by
      apply Finset.card_le_card
      intro e he
      obtain ⟨p, hp, he'⟩ := Finset.mem_biUnion.mp (support_sum he)
      have hep : e ∈ ({d p} : Finset _) := by
        rw [hd p] at he'
        exact support_monomial_subset he'
      exact Finset.mem_image.mpr ⟨p, hp, (Finset.mem_singleton.mp hep).symm⟩
    _ ≤ Fintype.card (BoundedPolynomial K k) := Finset.card_image_le
    _ = _ := (Fintype.card_congr (boundedPolynomialEquiv k)).trans (by simp)

end Andreev.Cost

#print axioms Andreev.Cost.source_support
