import Grid.ShortestCountFormulas

namespace Grid.Isolation.Shortest
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {X D T : Finset G} {F : Finset (Term G)} {H : Finset (G × G)}

private theorem neg_card (h : Valid X D ∅ T) (hH : H ⊆ allowedArcs D T) {u : G} (hu : u ∈ T) :
    (extraLiterals D H u).card = (H.filter fun p => p.1 = u).card := by
  rw [extraLiterals, card_biUnion]
  · have one (p : G × G) (hp : p ∈ H.filter fun p => p.1 = u) :
        (shift D p.2 \ shift D u).card = 1 := by
      obtain ⟨hpH, hpu⟩ := mem_filter.mp hp
      have hc := (mem_allowedArcs.mp (hH hpH)).2.2
      simpa only [hpu] using hc
    rw [sum_const_nat one, Nat.mul_one]
  · rintro ⟨v₁, v⟩ hv ⟨w₁, w⟩ hw ne
    obtain ⟨hvH, hv₁⟩ := mem_filter.mp hv
    obtain ⟨hwH, hw₁⟩ := mem_filter.mp hw
    change v₁ = u at hv₁
    change w₁ = u at hw₁
    subst v₁
    subst w₁
    obtain ⟨_, hvT, hvc⟩ := mem_allowedArcs.mp (hH hvH)
    obtain ⟨_, hwT, hwc⟩ := mem_allowedArcs.mp (hH hwH)
    apply disjoint_left.mpr
    intro x hxd hxe
    have inside (z : G) (hx : x ∈ shift D z \ shift D u)
        (hc : (shift D z \ shift D u).card = 1) : shift D z ⊆ insert x (shift D u) := by
      obtain ⟨y, hy⟩ := card_eq_one.mp hc
      have hxy := mem_singleton.mp (hy ▸ hx)
      intro a ha
      by_cases hau : a ∈ shift D u
      · exact mem_insert_of_mem hau
      · exact mem_insert.mpr (Or.inl ((mem_singleton.mp (hy ▸ mem_sdiff.mpr ⟨ha, hau⟩)).trans hxy.symm))
    have vn : v ≠ u := fun e => no_allowed_loop (e ▸ hH hvH)
    have wn : w ≠ u := fun e => no_allowed_loop (e ▸ hH hwH)
    exact ne (congrArg (u, ·) (other_placement_unique h hu hvT hwT vn wn
      (inside v hxd hvc) (inside w hxe hwc)))

theorem arc_formula_width (h : Valid X D ∅ T) (hH : H ⊆ allowedArcs D T) :
    formulaWidth (arcFormula D T H) = T.card * D.card + H.card := by
  have hd : D.Nonempty := by simpa using h.mask
  rw [formulaWidth, arcFormula, sum_image (fun u _ v _ e => arcTerm_injective hd e)]
  have he (u : G) (hu : u ∈ T) : (arcTerms D H u).width =
      D.card + (H.filter fun uv => uv.1 = u).card := by
    change (shift D u).card + (extraLiterals D H u).card = _
    rw [shift_card, neg_card h hH hu]
  rw [sum_congr rfl he, sum_add_distrib, sum_const_nat (fun _ _ => rfl)]
  have fibre := sum_fiberwise_of_maps_to (α := ℕ) (g := Prod.fst)
    (fun p hp => (mem_product.mp (allowed_in_product (hH hp))).1) (fun _ => (1 : ℕ))
  have hc : ∑ u ∈ T, (H.filter fun p => p.1 = u).card = H.card := by
    simpa only [← card_eq_sum_ones] using fibre
  rw [hc]

/-- Orientations available to a black-only shortest DNF, prior to fixing its width. -/
noncomputable def admissibleArcs (D T : Finset G) : Finset (Finset (G × G)) := by
  classical
  exact (allowedArcs D T).powerset.filter (HasSinks T)

theorem mem_admissibleArcs :
    H ∈ admissibleArcs D T ↔ H ⊆ allowedArcs D T ∧ HasSinks T H := by
  classical
  simp [admissibleArcs]

noncomputable def admissibleArcsAt (D T : Finset G) (j : ℕ) : Finset (Finset (G × G)) :=
  (admissibleArcs D T).filter fun H => H.card = j

theorem mem_admissibleArcsAt {j : ℕ} :
    H ∈ admissibleArcsAt D T j ↔ H ⊆ allowedArcs D T ∧ HasSinks T H ∧ H.card = j := by
  rw [admissibleArcsAt, mem_filter, mem_admissibleArcs, and_assoc]

theorem shortest_black_image (h : Valid X D ∅ T) :
    shortestDNFs X D ∅ T = (admissibleArcs D T).image (arcFormula D T) := by
  ext F
  rw [mem_image]
  constructor
  · intro hF
    obtain ⟨H, hH, hs, he⟩ := representation_by_arcs h hF
    exact ⟨H, mem_admissibleArcs.mpr ⟨hH, hs⟩, he⟩
  · rintro ⟨H, hH, rfl⟩
    exact arcFormula_shortest h (mem_admissibleArcs.mp hH).1 (mem_admissibleArcs.mp hH).2

theorem shortest_black_image_at (h : Valid X D ∅ T) (j : ℕ) :
    shortestDNFsAt X D ∅ T (T.card * D.card + j) =
      (admissibleArcsAt D T j).image (arcFormula D T) := by
  rw [shortestDNFsAt, shortest_black_image h, filter_image, admissibleArcsAt]
  congr 1
  apply filter_congr
  intro H hH
  rw [arc_formula_width h (mem_admissibleArcs.mp hH).1, Nat.add_right_inj]

theorem shortest_black_card (h : Valid X D ∅ T) :
    (shortestDNFs X D ∅ T).card = (admissibleArcs D T).card := by
  rw [shortest_black_image h, card_image_iff]
  intro H hH K hK he
  exact arcFormula_injective h (mem_admissibleArcs.mp hH).1 (mem_admissibleArcs.mp hK).1 he

theorem shortest_black_card_at (h : Valid X D ∅ T) (j : ℕ) :
    (shortestDNFsAt X D ∅ T (T.card * D.card + j)).card = (admissibleArcsAt D T j).card := by
  rw [shortest_black_image_at h, card_image_iff]
  intro H hH K hK he
  exact arcFormula_injective h (mem_admissibleArcsAt.mp hH).1 (mem_admissibleArcsAt.mp hK).1 he

/-- The bijection in the singleton case preserves the arc count as additional literals. -/
theorem singleton_DNF_image (h : Valid X D ∅ T) (hD : D.card = 1) (j : ℕ) :
    shortestDNFsAt X D ∅ T (T.card * D.card + j) = (acyclicDigraphs T j).image (arcFormula D T) := by
  rw [shortest_black_image_at h]
  congr 1
  ext H
  rw [mem_admissibleArcsAt, mem_acyclicDigraphs]
  constructor
  · rintro ⟨hH, hs, hc⟩
    obtain ⟨hp, ha⟩ := (singleton_acyclic hD).mp ⟨hH, hs⟩
    exact ⟨hp, hc, ha⟩
  · rintro ⟨hH, hc, ha⟩
    obtain ⟨hp, hs⟩ := (singleton_acyclic hD).mpr ⟨hH, ha⟩
    exact ⟨hp, hs, hc⟩

theorem theorem18_black_singleton (h : Valid X D ∅ T) (hD : D.card = 1) (j : ℕ) :
    (shortestDNFsAt X D ∅ T (T.card * D.card + j)).card = (acyclicDigraphs T j).card := by
  rw [singleton_DNF_image h hD, card_image_iff]
  intro H hH K hK he
  have a := mem_acyclicDigraphs.mp hH
  have b := mem_acyclicDigraphs.mp hK
  exact arcFormula_injective h ((singleton_acyclic hD).mpr ⟨a.1, a.2.2⟩).1
    ((singleton_acyclic hD).mpr ⟨b.1, b.2.2⟩).1 he

end Grid.Isolation.Shortest
