import SafeRoutes
import SegmentCopy
import Arms
import OrbitLinks

namespace Andreev.Routing

open Andreev.Word Andreev.Network Finset

/-- Only addresses in the chosen routes are retained, including the comparison edges. -/
theorem route_graph {K V E I : Type} [Field K] [Fintype K] [DecidableEq K]
    [Fintype V] [Fintype E] (H : Graph V E I)
    {c : K} {S r} {B : ℕ} (ht : Table c S r B) (hc : c ≠ 0) (hB : 1 ≤ B)
    (nodes : Fintype.card (Node V E) ≤ Fintype.card K)
    (hq : (256 * (Fintype.card (Port E) + 1) * B)^2 ≤ Fintype.card K) :
    ∃ F : Finset (Option K), 0 < F.card ∧ F.card ≤ Fintype.card (Port E) * (2 * B) ∧
      (∀ i ∈ F, Good c i) ∧
      Nonempty (CopyMap H (trimLeft F (orb 1) (orb c)) (trimRight F (orb 1) (orb c))) := by
  obtain ⟨index⟩ := Function.Embedding.nonempty_of_card_le nodes
  let a := index ∘ start H
  let b := index ∘ finish H
  have ab (i) : a i ≠ b i := fun e => start_ne_finish H i (index.injective e)
  obtain ⟨g, P, hp, good, sep⟩ := safe_routes a b ab ht hc hB hq
  have meet (i j) (hm : Meets LEnd (REnd c) (P i) (P j)) :
      start H i = start H j ∨ start H i = finish H j ∨
      finish H i = start H j ∨ finish H i = finish H j := by
    by_contra hn
    push_neg at hn
    exact orbit_separate hc (sep i j
      ⟨fun e => hn.1 (index.injective e), fun e => hn.2.1 (index.injective e),
        fun e => hn.2.2.1 (index.injective e), fun e => hn.2.2.2 (index.injective e)⟩) hm
  obtain ⟨R, M, hs, hv, he⟩ := arms H LEnd (REnd c) P (g ∘ index)
    (fun i => ⟨(hp i).1, (hp i).2.1, orbit_linked hc (hp i).2.2.1⟩) meet
  obtain ⟨F, hF, sub, copy⟩ := segment_copy H (orb 1) (orb c) hs
  have used (i) (hi : i ∈ F) : ∃ j, i ∈ P j := by
    rcases sub i hi with ⟨v,hv'⟩ | ⟨e,he'⟩
    · exact hv v i hv'
    · exact he e i he'
  refine ⟨F, hF, ?_, ?_, copy⟩
  · have hsub : F ⊆ univ.biUnion P := by
      intro i hi
      obtain ⟨j,hj⟩ := used i hi
      exact mem_biUnion.mpr ⟨j,mem_univ _,hj⟩
    exact (card_le_card hsub).trans
      ((card_biUnion_le_card_mul univ P _ fun i _ => (hp i).2.2.2).trans (by rw [card_univ]))
  · intro i hi
    obtain ⟨j,hj⟩ := used i hi
    exact good j i hj

#print axioms route_graph

end Andreev.Routing
