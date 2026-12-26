import Grid.ShortestCountWeights

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {D T : Finset G} {H : Finset (G × G)} {u v : G}

/-- Each undirected edge is represented by its increasing ordering. -/
def edges (D T : Finset G) : Finset (G × G) :=
  (allowedArcs D T).filter fun uv => uv.1 < uv.2

private def increasing (p : G × G) : G × G := if p.1 < p.2 then p else p.swap

private abbrev OrientationChoice (G : Type) := Σ _ : Finset (G × G), Finset (G × G)

private def chooseOrientation (s : OrientationChoice G) : Finset (G × G) :=
  s.2 ∪ (s.1 \ s.2).image Prod.swap

private theorem mem_chooseOrientation {s : OrientationChoice G} :
    (u, v) ∈ chooseOrientation s ↔ (u, v) ∈ s.2 ∨ (v, u) ∈ s.1 \ s.2 := by
  rw [chooseOrientation, mem_union]
  apply or_congr Iff.rfl
  constructor
  · intro hm
    obtain ⟨p, hp, he⟩ := mem_image.mp hm
    have e : p = (v, u) := by simpa using congrArg Prod.swap he
    exact e ▸ hp
  · intro hp
    exact mem_image.mpr ⟨(v, u), hp, rfl⟩

private theorem choose_allowed {s : OrientationChoice G} (hS : s.1 ⊆ edges D T)
    (hQ : s.2 ⊆ s.1) : chooseOrientation s ⊆ allowedArcs D T := by
  rintro ⟨u, v⟩ hp
  rcases mem_chooseOrientation.mp hp with hf | hb
  · exact (mem_filter.mp (hS (hQ hf))).1
  · exact allowed_reverse (mem_filter.mp (hS (mem_sdiff.mp hb).1)).1

private theorem choose_no_opposites {s : OrientationChoice G} (hS : s.1 ⊆ edges D T)
    (hQ : s.2 ⊆ s.1) : NoOpposites (chooseOrientation s) := by
  intro u v huv hvu
  rcases mem_chooseOrientation.mp huv with hf | hb
  · rcases mem_chooseOrientation.mp hvu with hf' | hb'
    · exact lt_asymm (mem_filter.mp (hS (hQ hf))).2 (mem_filter.mp (hS (hQ hf'))).2
    · exact (mem_sdiff.mp hb').2 hf
  · rcases mem_chooseOrientation.mp hvu with hf' | hb'
    · exact (mem_sdiff.mp hb).2 hf'
    · exact lt_asymm (mem_filter.mp (hS (mem_sdiff.mp hb').1)).2
        (mem_filter.mp (hS (mem_sdiff.mp hb).1)).2

private theorem choose_forward {s : OrientationChoice G} (hS : s.1 ⊆ edges D T)
    (hQ : s.2 ⊆ s.1) : (chooseOrientation s).filter (fun uv => uv.1 < uv.2) = s.2 := by
  ext p
  obtain ⟨u, v⟩ := p
  rw [mem_filter, mem_chooseOrientation]
  constructor
  · rintro ⟨hf | hb, hlt⟩
    · exact hf
    · exact (lt_asymm hlt (mem_filter.mp (hS (mem_sdiff.mp hb).1)).2).elim
  · intro hf
    exact ⟨Or.inl hf, (mem_filter.mp (hS (hQ hf))).2⟩

private theorem choose_underlying {s : OrientationChoice G} (hS : s.1 ⊆ edges D T)
    (hQ : s.2 ⊆ s.1) : (chooseOrientation s).image increasing = s.1 := by
  unfold chooseOrientation
  rw [image_union, image_image]
  have keep : s.2.image increasing = s.2 := by
    conv_rhs => rw [← image_id (s := s.2)]
    exact image_congr (fun p hp => if_pos (mem_filter.mp (hS (hQ hp))).2)
  have flip : (s.1 \ s.2).image (increasing ∘ Prod.swap) = s.1 \ s.2 := by
    conv_rhs => rw [← image_id (s := s.1 \ s.2)]
    apply image_congr
    intro p hp
    have hlt := (mem_filter.mp (hS (mem_sdiff.mp hp).1)).2
    simp [increasing, hlt.not_lt]
  rw [keep, flip, union_comm, sdiff_union_of_subset hQ]

private theorem choose_inj {s t : OrientationChoice G}
    (hs : s.1 ⊆ edges D T) (hq : s.2 ⊆ s.1) (ht : t.1 ⊆ edges D T) (hr : t.2 ⊆ t.1)
    (he : chooseOrientation s = chooseOrientation t) : s = t := by
  have e1 := congrArg (fun H => H.image increasing) he
  have e2 := congrArg (fun H : Finset (G × G) => H.filter (fun p => p.1 < p.2)) he
  dsimp only at e1 e2
  rw [choose_underlying hs hq, choose_underlying ht hr] at e1
  rw [choose_forward hs hq, choose_forward ht hr] at e2
  exact Sigma.ext e1 (heq_of_eq e2)

private theorem choose_card {s : OrientationChoice G} (hS : s.1 ⊆ edges D T)
    (hQ : s.2 ⊆ s.1) : (chooseOrientation s).card = s.1.card := by
  have dis : Disjoint s.2 ((s.1 \ s.2).image Prod.swap) := by
    apply disjoint_left.mpr
    intro p hp hq
    obtain ⟨q, hq', rfl⟩ := mem_image.mp hq
    exact lt_asymm (mem_filter.mp (hS (hQ hp))).2 (mem_filter.mp (hS (mem_sdiff.mp hq').1)).2
  rw [chooseOrientation, card_union_of_disjoint dis,
    card_image_of_injective _ Prod.swap_injective, add_comm, card_sdiff_add_card_eq_card hQ]

private theorem choose_surj (hH : H ⊆ allowedArcs D T) (hno : NoOpposites H) :
    ∃ s : OrientationChoice G, s.1 ⊆ edges D T ∧ s.2 ⊆ s.1 ∧ chooseOrientation s = H := by
  let s := H.image increasing
  let q := H.filter fun uv => uv.1 < uv.2
  have hS : s ⊆ edges D T := by
    intro p hp
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := mem_image.mp hp
    by_cases hlt : u < v
    · exact mem_filter.mpr ⟨by simpa [increasing, hlt] using hH huv, by simp [increasing, hlt]⟩
    · have hne : v ≠ u := fun e => no_allowed_loop (e ▸ hH huv)
      have hgt := lt_of_le_of_ne (le_of_not_gt hlt) hne
      exact mem_filter.mpr
        ⟨by simpa [increasing, hlt, Prod.swap] using allowed_reverse (hH huv),
          by simp [increasing, hlt, Prod.swap, hgt]⟩
  have hQ : q ⊆ s := by
    intro p hp
    obtain ⟨hpH, hlt⟩ := mem_filter.mp hp
    exact mem_image.mpr ⟨p, hpH, if_pos hlt⟩
  refine ⟨⟨s, q⟩, hS, hQ, ?_⟩
  ext p
  obtain ⟨u, v⟩ := p
  rw [mem_chooseOrientation]
  constructor
  · rintro (hf | hr)
    · exact (mem_filter.mp hf).1
    · obtain ⟨hrev, notForward⟩ := mem_sdiff.mp hr
      have hgt := (mem_filter.mp (hS hrev)).2
      obtain ⟨⟨w, z⟩, hpH, eq⟩ := mem_image.mp hrev
      by_cases hwz : w < z
      · have e : (w, z) = (v, u) := by simpa [increasing, hwz] using eq
        exact (notForward (mem_filter.mpr ⟨e ▸ hpH, hgt⟩)).elim
      · have e : (z, w) = (v, u) := by simpa [increasing, hwz, Prod.swap] using eq
        have rev : (w, z) = (u, v) := by simpa using congrArg Prod.swap e
        exact rev ▸ hpH
  · intro hp
    by_cases huv : u < v
    · exact Or.inl (mem_filter.mpr ⟨hp, huv⟩)
    · refine Or.inr (mem_sdiff.mpr ⟨mem_image.mpr ⟨(u, v), hp, ?_⟩, ?_⟩)
      · simp [increasing, huv, Prod.swap]
      · intro hh
        exact hno u v hp (mem_filter.mp hh).1

private def choices (E : Finset (G × G)) : Finset (OrientationChoice G) :=
  E.powerset.sigma fun S => S.powerset

private def choicesAt (E : Finset (G × G)) (j : ℕ) : Finset (OrientationChoice G) :=
  (E.powersetCard j).sigma fun S => S.powerset

private theorem mem_choices {E : Finset (G × G)} {s : OrientationChoice G} :
    s ∈ choices E ↔ s.1 ⊆ E ∧ s.2 ⊆ s.1 := by
  simp [choices]

private theorem mem_choicesAt {E : Finset (G × G)} {s : OrientationChoice G} {j : ℕ} :
    s ∈ choicesAt E j ↔ s.1 ⊆ E ∧ s.2 ⊆ s.1 ∧ s.1.card = j := by
  simp [choicesAt, and_assoc, and_left_comm, and_comm]

theorem sinks_no_opposites (hs : HasSinks T H) (hH : H ⊆ allowedArcs D T) : NoOpposites H := by
  intro u v huv hvu
  obtain ⟨hu, hv, _⟩ := mem_allowedArcs.mp (hH huv)
  have sub : ({u, v} : Finset G) ⊆ T := by
    intro w hw
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact hu
    · exact hv
  obtain ⟨w, hw, hwout⟩ := hs {u, v} sub (insert_nonempty _ _)
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl
  · exact hwout v (mem_insert_of_mem (mem_singleton_self v)) huv
  · exact hwout u (mem_insert_self _ _) hvu

private theorem admissible_by_choice (hD : 1 < D.card) :
    admissibleArcs D T = (choices (edges D T)).image chooseOrientation := by
  ext H
  rw [mem_admissibleArcs, mem_image]
  constructor
  · rintro ⟨hH, hs⟩
    obtain ⟨s, hS, hQ, he⟩ := choose_surj hH (sinks_no_opposites hs hH)
    exact ⟨s, mem_choices.mpr ⟨hS, hQ⟩, he⟩
  · rintro ⟨s, hm, rfl⟩
    obtain ⟨hS, hQ⟩ := mem_choices.mp hm
    exact ⟨choose_allowed hS hQ, path_sinks hD (choose_allowed hS hQ) (choose_no_opposites hS hQ)⟩

private theorem admissible_at_by_choice (hD : 1 < D.card) (j : ℕ) :
    admissibleArcsAt D T j = (choicesAt (edges D T) j).image chooseOrientation := by
  rw [admissibleArcsAt, admissible_by_choice hD, filter_image]
  congr 1
  ext s
  rw [mem_filter, mem_choices, mem_choicesAt]
  constructor
  · rintro ⟨⟨hS, hQ⟩, hc⟩
    exact ⟨hS, hQ, (choose_card hS hQ).symm.trans hc⟩
  · rintro ⟨hS, hQ, hc⟩
    exact ⟨⟨hS, hQ⟩, (choose_card hS hQ).trans hc⟩

theorem admissible_count (hD : 1 < D.card) :
    (admissibleArcs D T).card = 3 ^ (edges D T).card := by
  rw [admissible_by_choice hD, card_image_iff.mpr]
  · unfold choices
    rw [card_sigma]
    simp only [card_powerset]
    simpa using sum_pow_mul_eq_add_pow (2 : ℕ) 1 (edges D T)
  · intro s hs t ht he
    obtain ⟨hs, hp⟩ := mem_choices.mp hs
    obtain ⟨ht, hq⟩ := mem_choices.mp ht
    exact choose_inj hs hp ht hq he

theorem admissible_count_at (hD : 1 < D.card) (j : ℕ) :
    (admissibleArcsAt D T j).card = 2 ^ j * (edges D T).card.choose j := by
  rw [admissible_at_by_choice hD, card_image_iff.mpr]
  · unfold choicesAt
    rw [card_sigma]
    simp only [card_powerset]
    rw [sum_const_nat (fun s hs => by rw [(mem_powersetCard.mp hs).2]), card_powersetCard, mul_comm]
  · intro s hs t ht he
    obtain ⟨hs, hp, _⟩ := mem_choicesAt.mp hs
    obtain ⟨ht, hq, _⟩ := mem_choicesAt.mp ht
    exact choose_inj hs hp ht hq he

end Grid.Isolation.Shortest
