import AffineFamily

namespace Andreev.Two.Affine

variable {F X U : Type} [Field F]

theorem unique_fill (N : (AllSites X U → F) →ₗ[F] (AllSites X U → F))
    (g : (X → F) → U → F)
    (mid : ∀ v u, N v (.inr (.inl u)) = v (.inr (.inr u)))
    (last : ∀ v u, N v (.inr (.inr u)) = g (visible v) u) (f : X → F) :
    ∃! v : AllSites X U → F,
      (∀ i, v (.inl i) = f i) ∧ (∀ j, v (.inr j) = N v (.inr j)) := by
  let fill : AllSites X U → F := Sum.elim f (Sum.elim (g f) (g f))
  refine ⟨fill, ⟨fun _ => rfl, ?_⟩, ?_⟩
  · intro j
    cases j with
    | inl u => exact (mid fill u).symm
    | inr u => exact (last fill u).symm
  · intro v hv
    have read : visible v = f := funext hv.1
    have tail (u : U) : v (.inr (.inr u)) = g f u := by
      rw [hv.2 (.inr u), last, read]
    funext j
    cases j with
    | inl i => exact hv.1 i
    | inr j =>
      cases j with
      | inl u => exact (hv.2 (.inl u)).trans ((mid v u).trans (tail u))
      | inr u => exact tail u

theorem fill_correct [Fintype U] [DecidableEq X]
    (N : (AllSites X U → F) →ₗ[F] (AllSites X U → F))
    (g : (X → F) → U → F)
    (mid : ∀ v u, N v (.inr (.inl u)) = v (.inr (.inr u)))
    (last : ∀ v u, N v (.inr (.inr u)) = g (visible v) u) (a : U ↪ X)
    (z : (X → F) → X → F)
    (top : ∀ v i, N v (.inl i) =
      z (visible v) i + ∑ u, if a u = i then v (.inr (.inl u)) else 0)
    (f : X → F) (v : AllSites X U → F) (h : ∀ i, v (.inl i) = f i)
    (k : ∀ j, v (.inr j) = N v (.inr j)) (i : X) :
    N v (.inl i) = z f i + ∑ u, if a u = i then g f u else 0 := by
  have read : visible v = f := funext h
  have middle (u : U) : v (.inr (.inl u)) = g f u := by
    rw [k (.inl u), mid, k (.inr u), last, read]
  rw [top, read]
  simp only [middle]

end Andreev.Two.Affine

#print axioms Andreev.Two.Affine.unique_fill
#print axioms Andreev.Two.Affine.fill_correct
