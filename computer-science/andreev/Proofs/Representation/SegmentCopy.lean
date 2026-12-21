import RegionCopy
import Expand

namespace Andreev.Routing

open Andreev.Network Finset

/-- Keep the expanded copy regions and one crossing address for each comparison. -/
theorem segment_copy {V E I A Y Z : Type} [Fintype V] [Fintype E] [Fintype A]
    [DecidableEq Y] [DecidableEq Z] (H : Graph V E I) (l : A → Y) (r : A → Z)
    {R : V → Finset A} {M : E → Finset A}
    (h : Segments H (fun i => Sum.inl (l i)) (fun i => Sum.inr (r i)) R M) :
    ∃ F : Finset A, 0 < F.card ∧
      (∀ i ∈ F, (∃ v, i ∈ R v) ∨ ∃ e, i ∈ M e) ∧
      Nonempty (CopyMap H (trimLeft F l r) (trimRight F l r)) := by
  classical
  obtain ⟨U, hu, allowed, cross⟩ := expand h
  choose d dm edge using cross
  have inj : Function.Injective d := by
    intro e f hef
    exact h.eq_of_shared_address (dm e) (hef.symm ▸ dm f)
  let D : E ↪ A := ⟨d, inj⟩
  let F := (univ.biUnion U) ∪ univ.image D
  have mem (i : A) : i ∈ F ↔ (∃ v, i ∈ U v) ∨ i ∈ Set.range D := by
    simp [F, Set.mem_range]
  refine ⟨F, card_pos.mpr ⟨D H.anchor, (mem _).mpr (Or.inr ⟨_, rfl⟩)⟩,
    ?_, region_copy l r U D F hu edge mem⟩
  intro i hi
  rcases (mem _).mp hi with ⟨v, hv⟩ | ⟨e, rfl⟩
  · exact (allowed v i hv).imp_left fun h => ⟨v, h⟩
  · exact Or.inr ⟨e, dm e⟩

#print axioms segment_copy

end Andreev.Routing
