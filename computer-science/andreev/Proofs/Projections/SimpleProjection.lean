import SimpleWeights
import ImageSupport

namespace Andreev.Direct

open Andreev.Cuts MvPolynomial

theorem simple_projection {A B R : Type} [Field R] {f : MvPolynomial A R}
    {g : MvPolynomial B R} (h : SimpleProjection R f g) : DG29.NW.IsProjection f g := by
  obtain ⟨σ, cells, heval⟩ := h
  refine ⟨σ, fun i => ?_, heval⟩
  rcases cells i with hzero | hone | hx
  · exact Or.inl ⟨0, by simpa using hzero⟩
  · exact Or.inl ⟨1, by simpa using hone⟩
  · exact Or.inr hx

theorem simple_positive {K B : Type} [Field K] [Fintype K] {k : ℕ}
    {g : MvPolynomial B ℝ}
    (h : SimpleProjection ℝ (Andreev.Projection.nisanWigderson K ℝ k) g) :
    PositiveImage K k g := by
  obtain ⟨σ, cells, heval⟩ := h
  have factors : ∀ c, ∃ a : Factor ℝ B, asPoly a = σ c ∧ 0 ≤ scalar a := by
    intro c
    rcases cells c with hzero | hone | ⟨j, hx⟩
    · exact ⟨Sum.inl 0, by simpa [asPoly] using hzero.symm, le_rfl⟩
    · exact ⟨Sum.inl 1, by simpa [asPoly] using hone.symm, zero_le_one⟩
    · exact ⟨Sum.inr j, hx.symm, zero_le_one⟩
  choose u hu hnonneg using factors
  refine ⟨u, hnonneg, ?_⟩
  rw [imageNW, funext hu]
  exact heval

#print axioms Andreev.Direct.simple_projection
#print axioms Andreev.Direct.simple_positive

end Andreev.Direct
