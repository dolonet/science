import TourCard
import HCChain
import ImageSupport

namespace Andreev.Direct

open Andreev.Cuts Andreev.Projection

theorem image_of_projection {K F X : Type} [Field K] [Fintype K] [Field F]
    {k : ℕ} {g : MvPolynomial X F}
    (h : DG29.NW.IsProjection (nisanWigderson K F k) g) :
    ∃ u : K × K → Factor F X, imageNW k u = g := by
  obtain ⟨σ, cells, heval⟩ := h
  have factors : ∀ c, ∃ a : Factor F X, asPoly a = σ c := by
    intro c
    rcases cells c with ⟨a, ha⟩ | ⟨j, hj⟩
    · exact ⟨Sum.inl a, ha.symm⟩
    · exact ⟨Sum.inr j, hj.symm⟩
  let u := fun c => Classical.choose (factors c)
  have hu : (fun c => asPoly (u c)) = σ :=
    funext fun c => Classical.choose_spec (factors c)
  exact ⟨u, by rw [imageNW, hu]; exact heval⟩

theorem direct_support {K F : Type} [Field K] [Fintype K] [Field F] {n k : ℕ}
    (h : DG29.NW.IsProjection (nisanWigderson K F k) (DG29.NW.HC F n)) :
    (n+1).factorial ≤ Fintype.card K ^ (k+1) := by
  obtain ⟨u, hu⟩ := image_of_projection h
  have hs : (DG29.NW.HC F n).support.card = (n+1).factorial := by
    simpa [DG29.NW.HC] using tour_support (0 : DG29.NW.Vert n) F
  rw [← hs, ← hu]
  exact image_card k u

#print axioms Andreev.Direct.image_of_projection
#print axioms Andreev.Direct.direct_support

end Andreev.Direct
