import ImageSupport

namespace Andreev.Cuts

open Andreev.Projection MvPolynomial

attribute [local instance] boundedPolynomialFintype

variable {K X Y : Type} [Field K] [Fintype K] {k : ℕ} {g : MvPolynomial X ℝ}

/-- Nonnegative cell projections compose with nonnegative substitutions. -/
theorem PositiveImage.substitute (h : PositiveImage K k g) (f : X → Factor ℝ Y)
    (pos : ∀ i, 0 ≤ scalar (f i)) :
    PositiveImage K k (MvPolynomial.eval₂Hom MvPolynomial.C (fun i => asPoly (f i)) g) := by
  obtain ⟨u, hu, rfl⟩ := h
  let v : K × K → Factor ℝ Y := fun c => Sum.elim Sum.inl f (u c)
  refine ⟨v, ?_, ?_⟩
  · intro c
    have hc := hu c
    cases huc : u c with
    | inl a => simpa [v, huc] using hc
    | inr i => simpa [v, huc] using pos i
  · simp only [imageNW, nisanWigderson, map_sum, map_prod, eval₂Hom_X']
    apply Finset.sum_congr rfl
    intro p _
    apply Finset.prod_congr rfl
    intro x _
    dsimp [v]
    cases u (x, p.val.eval x) <;> simp [asPoly]

#print axioms Andreev.Cuts.PositiveImage.substitute

end Andreev.Cuts
