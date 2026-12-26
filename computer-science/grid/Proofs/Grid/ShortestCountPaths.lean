import Grid.ShortestCountArcs

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {D T : Finset G} {H : Finset (G × G)} {u v : G}

/-- Every increasing edge has the same displacement, determined by the two least mask cells. -/
theorem common_positive_step (hD : 1 < D.card) :
    ∃ a : G, 0 < a ∧ ∀ u v, (u, v) ∈ allowedArcs D T → u < v → v = u + a := by
  have hd : D.Nonempty := card_pos.mp (by omega)
  let p := D.min' hd
  have hp : p ∈ D := min'_mem _ _
  have subne : (D.erase p).Nonempty := card_pos.mp (by rw [card_erase_of_mem hp]; omega)
  let q := (D.erase p).min' subne
  have hq : q ∈ D.erase p := min'_mem _ _
  have hqp : p < q := lt_of_le_of_ne (min'_le _ _ (mem_of_mem_erase hq)) (mem_erase.mp hq).1.symm
  refine ⟨q - p, sub_pos.mpr hqp, ?_⟩
  intro u v huv hlt
  have back := (mem_allowedArcs.mp (allowed_reverse huv)).2.2
  obtain ⟨x, hx⟩ := card_eq_one.mp back
  have first : p + u ∈ shift D u \ shift D v := by
    refine mem_sdiff.mpr ⟨memShift p u hp, ?_⟩
    intro hm
    obtain ⟨b, hb, he⟩ := mem_image.mp hm
    exact (add_lt_add_of_le_of_lt (min'_le D b hb) hlt).ne he.symm
  have hxP := mem_singleton.mp (hx ▸ first)
  have second : q + u ∈ shift D v := by
    by_contra no
    have e := mem_singleton.mp (hx ▸ mem_sdiff.mpr ⟨memShift q u (mem_of_mem_erase hq), no⟩)
    exact hqp.ne (add_right_cancel (hxP.trans e.symm))
  obtain ⟨b, hb, he⟩ := mem_image.mp second
  have hbq : b < q := by
    by_contra hbl
    exact (add_lt_add_of_le_of_lt (le_of_not_gt hbl) hlt).ne he.symm
  have hbp : b = p := by
    by_contra ne
    exact (not_le_of_gt hbq) (min'_le _ _ (mem_erase.mpr ⟨ne, hb⟩))
  rw [hbp] at he
  calc
    v = (p + v) - p := (add_sub_cancel_left p v).symm
    _ = (q + u) - p := by rw [he]
    _ = u + (q - p) := by rw [add_comm q u, add_sub_assoc]

/-- On the path graph, forbidding opposite arcs already guarantees induced sinks. -/
theorem path_sinks (hD : 1 < D.card) (hH : H ⊆ allowedArcs D T) (hno : NoOpposites H) :
    HasSinks T H := by
  classical
  obtain ⟨a, ha, step⟩ := common_positive_step (D := D) (T := T) hD
  have moves (u v : G) (h : (u, v) ∈ H) : v = u + a ∨ u = v + a := by
    rcases lt_trichotomy u v with hlt | he | hgt
    · exact Or.inl (step u v (hH h) hlt)
    · exact (no_allowed_loop (he ▸ hH h)).elim
    · exact Or.inr (step v u (allowed_reverse (hH h)) hgt)
  intro S _ hs
  by_contra no
  have outgoing (u : G) (hu : u ∈ S) : ∃ v ∈ S, (u, v) ∈ H := by
    by_contra none
    exact no ⟨u, hu, fun v hv h => none ⟨v, hv, h⟩⟩
  let F := S.filter fun u => u + a ∈ S ∧ (u, u + a) ∈ H
  by_cases hn : F.Nonempty
  · let m := F.max' hn
    obtain ⟨_, hmS, hmH⟩ := mem_filter.mp (max'_mem F hn)
    obtain ⟨v, hvS, hvH⟩ := outgoing (m + a) hmS
    rcases moves (m + a) v hvH with hforward | hback
    · rw [hforward] at hvS hvH
      have hmF : m + a ∈ F := mem_filter.mpr ⟨hmS, hvS, hvH⟩
      exact (lt_add_of_pos_right _ ha).not_le (le_max' _ _ hmF)
    · have he : m = v := add_right_cancel hback
      exact hno m (m + a) hmH (he.symm ▸ hvH)
  · let m := S.min' hs
    have hm : m ∈ S := min'_mem _ _
    obtain ⟨v, hvS, hvH⟩ := outgoing m hm
    rcases moves m v hvH with hforward | hback
    · rw [hforward] at hvS hvH
      exact hn ⟨m, mem_filter.mpr ⟨hm, hvS, hvH⟩⟩
    · have hlt : v < m := hback.symm ▸ lt_add_of_pos_right _ ha
      exact hlt.not_le (min'_le _ _ hvS)

/-- With one prescribed cell the candidate graph is complete. -/
theorem singleton_arcs (hD : D.card = 1) :
    (u, v) ∈ allowedArcs D T ↔ u ∈ T ∧ v ∈ T ∧ u ≠ v := by
  obtain ⟨x, rfl⟩ := card_eq_one.mp hD
  rw [mem_allowedArcs]
  by_cases he : u = v
  · subst v
    simp
  · have hneq : x + v ≠ x + u := fun h => he (add_left_cancel h).symm
    have hdiff : ({x + v} : Finset G) \ {x + u} = {x + v} := by
      ext y
      simp only [mem_sdiff, mem_singleton]
      exact ⟨And.left, fun hy => ⟨hy, hy.symm ▸ hneq⟩⟩
    simp [shift, hdiff, he]

end Grid.Isolation.Shortest
