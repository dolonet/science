import Grid.IsolationShortest

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X D T E : Finset G} {R : G → Term G} {u v w x : G}

/-- Candidate arcs are both orientations of each pair differing by one cell. -/
def allowedArcs (D T : Finset G) : Finset (G × G) :=
  (T ×ˢ T).filter fun uv => (shift D uv.2 \ shift D uv.1).card = 1

theorem mem_allowedArcs :
    (u, v) ∈ allowedArcs D T ↔
      u ∈ T ∧ v ∈ T ∧ (shift D v \ shift D u).card = 1 := by
  simp [allowedArcs, and_assoc]

private theorem mask_ne (h : Valid X D ∅ T) : D.Nonempty := by
  simpa using h.mask

theorem no_allowed_loop (h : (u, u) ∈ allowedArcs D T) : False := by
  have hc := (mem_allowedArcs.mp h).2.2
  simp at hc

theorem allowed_reverse (h : (u, v) ∈ allowedArcs D T) : (v, u) ∈ allowedArcs D T := by
  obtain ⟨hu, hv, hc⟩ := mem_allowedArcs.mp h
  have a := card_sdiff_add_card_eq_card (s := shift D v ∩ shift D u) (t := shift D v)
    (inter_subset_left ..)
  have b := card_sdiff_add_card_eq_card (s := shift D u ∩ shift D v) (t := shift D u)
    (inter_subset_left ..)
  have simplify (s t : Finset G) : s \ (s ∩ t) = s \ t := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  simp only [simplify, shift_card] at a b
  rw [inter_comm (shift D u) (shift D v)] at b
  exact mem_allowedArcs.mpr ⟨hv, hu, by omega⟩

private def matching (D T E : Finset G) : Finset G :=
  T.filter fun v => shift D v ⊆ E

private theorem matching_at_most_two (h : Valid X D ∅ T) (hu : u ∈ T) :
    (matching D T (insert x (shift D u))).card ≤ 2 := by
  let S := matching D T (insert x (shift D u))
  have hs : Valid (insert x (shift D u)) D ∅ S := by
    refine ⟨by simp, h.mask, ⟨u, mem_filter.mpr ⟨hu, subset_insert _ _⟩⟩, ?_⟩
    intro t ht
    simpa using (mem_filter.mp ht).2
  have hc := (cellBounds hs).1.trans (card_le_card (cellsIn hs))
  have he := card_insert_le x (shift D u)
  rw [shift_card] at he
  rw [union_empty] at hc
  change S.card ≤ 2
  omega

/-- At most one other placement fits after a single free cell turns black. -/
theorem other_placement_unique (h : Valid X D ∅ T) (hu : u ∈ T)
    (hv : v ∈ T) (hw : w ∈ T) (hvu : v ≠ u) (hwu : w ≠ u)
    (hvi : shift D v ⊆ insert x (shift D u)) (hwi : shift D w ⊆ insert x (shift D u)) :
    v = w := by
  by_contra hvw
  have hsub : ({v, w, u} : Finset G) ⊆ matching D T (insert x (shift D u)) := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact mem_filter.mpr ⟨hv, hvi⟩
    · exact mem_filter.mpr ⟨hw, hwi⟩
    · exact mem_filter.mpr ⟨hu, subset_insert _ _⟩
  have hc := (card_le_card hsub).trans (matching_at_most_two (x := x) h hu)
  simp [hvw, hvu, hwu] at hc

theorem one_difference (h : Valid X D ∅ T) (hvu : v ≠ u)
    (hsub : shift D v ⊆ insert x (shift D u)) :
    shift D v \ shift D u = {x} := by
  have hx : ∀ a ∈ shift D v \ shift D u, a = x := fun a ha =>
    (mem_insert.mp (hsub (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2
  obtain ⟨a, ha⟩ := sdiff_nonempty.mpr (fun z => hvu (shiftUnique (mask_ne h) z))
  exact Subset.antisymm (fun a ha => mem_singleton.mpr (hx a ha))
    (singleton_subset_iff.mpr (hx a ha ▸ ha))

/-- A negative literal in the term for a black placement identifies one arc. -/
theorem literal_has_arc (h : Valid X D ∅ T) (r : Represents X D ∅ T T R)
    (pos : ∀ u ∈ T, (R u).pos = shift D u) (hu : u ∈ T) (hx : x ∈ (R u).neg) :
    ∃ v ∈ T, v ≠ u ∧ shift D v \ shift D u = {x} := by
  have hxX := r.onScreen u hu (mem_union_right _ hx)
  have Efit : insert x (shift D u) ⊆ X := insert_subset hxX (h.black hu)
  have Eaccept : Search D ∅ T (insert x (shift D u)) :=
    ⟨u, hu, subset_insert _ _, by simp⟩
  obtain ⟨v, hv, hm⟩ := (r.eval _ Efit).mp Eaccept
  have hne : v ≠ u := by
    rintro rfl
    exact disjoint_left.mp hm.2 hx (mem_insert_self _ _)
  have hvs : shift D v ⊆ insert x (shift D u) := by simpa [← pos v hv] using hm.1
  exact ⟨v, hv, hne, one_difference h hne hvs⟩

/-- Every nonempty induced subgraph has a sink, a finite characterization of acyclicity. -/
def HasSinks (T : Finset G) (H : Finset (G × G)) : Prop :=
  ∀ S ⊆ T, S.Nonempty → ∃ u ∈ S, ∀ v ∈ S, (u, v) ∉ H

def extraLiterals (D : Finset G) (H : Finset (G × G)) (u : G) : Finset G :=
  (H.filter fun uv => uv.1 = u).biUnion fun uv => shift D uv.2 \ shift D u

theorem mem_extraLiterals {H : Finset (G × G)} :
    x ∈ extraLiterals D H u ↔ ∃ v, (u, v) ∈ H ∧ x ∈ shift D v \ shift D u := by
  rw [extraLiterals, mem_biUnion]
  constructor
  · rintro ⟨⟨s, v⟩, hx, hx'⟩
    obtain ⟨hs, rfl⟩ := mem_filter.mp hx
    exact ⟨v, hs, hx'⟩
  · rintro ⟨v, hv, h⟩
    exact ⟨(u, v), mem_filter.mpr ⟨hv, rfl⟩, h⟩

def arcTerms (D : Finset G) (H : Finset (G × G)) (u : G) : Term G :=
  ⟨shift D u, extraLiterals D H u⟩

/-- An induced sink provides a term that survives all the added negative literals. -/
theorem arc_represents (h : Valid X D ∅ T) {H : Finset (G × G)}
    (hH : H ⊆ allowedArcs D T) (hs : HasSinks T H) :
    Represents X D ∅ T T (arcTerms D H) := by
  constructor
  · intro u hu x hx
    rcases mem_union.mp hx with hp | hn
    · exact h.black hu hp
    · obtain ⟨v, hv, hl⟩ := mem_extraLiterals.mp hn
      exact h.black (mem_allowedArcs.mp (hH hv)).2.1 (mem_sdiff.mp hl).1
  · intro E _
    constructor
    · rintro ⟨u, hu, hpos, _⟩
      let S := matching D T E
      obtain ⟨v, hv, hvout⟩ := hs S (filter_subset _ _) ⟨u, mem_filter.mpr ⟨hu, hpos⟩⟩
      obtain ⟨hvT, hvpos⟩ := mem_filter.mp hv
      refine ⟨v, hvT, hvpos, disjoint_left.mpr ?_⟩
      intro x hx hxE
      obtain ⟨w, hw, hx'⟩ := mem_extraLiterals.mp hx
      have hwT := (mem_allowedArcs.mp (hH hw)).2.1
      have hd := (mem_allowedArcs.mp (hH hw)).2.2
      have he : shift D w \ shift D v = {x} :=
        (card_eq_one.mp hd).elim fun y hy => by
          have ex : x = y := mem_singleton.mp (hy ▸ hx')
          simpa [ex] using hy
      have hwm : w ∈ S := mem_filter.mpr ⟨hwT, fun y hy => by
        by_cases h : y ∈ shift D v
        · exact hvpos h
        · have e := mem_singleton.mp (he ▸ mem_sdiff.mpr ⟨hy, h⟩)
          exact e.symm ▸ hxE⟩
      exact hvout w hwm hw
    · rintro ⟨u, hu, hpos, _⟩
      exact ⟨u, hu, hpos, by simp⟩

end Grid.Isolation.Shortest
