import Grid.GreedyCoverEnumeration

namespace Grid.GreedyCover
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {U : Finset (Finset G)} {b : Bool}

abbrev Colouring (G : Type) := Σ _ : Finset G, Finset G

/-- A nonempty mask placed in the window, together with its black subset. -/
def placedColourings (X : Finset G) : Finset (Colouring G) :=
  (subsets X).sigma fun D => D.powerset

theorem placedColourings_card (X : Finset G) :
    (placedColourings X).card = 3 ^ X.card - 1 := by
  simpa only [placedColourings, card_sigma, card_powerset] using nonempty_colour_count X

/-- A start is safe when it fits and its individual placement accepts only positive rows. -/
def safeStarts (X : Finset G) (U : Finset (Finset G)) (c : Colouring G) : Finset G :=
  (fits X c.1).filter fun v => evaluate X ⟨c.1, c.2, {v}⟩ ⊆ U

private theorem evaluate_mono_starts (X D A : Finset G) {T S : Finset G} (h : T ⊆ S) :
    evaluate X ⟨D, A, T⟩ ⊆ evaluate X ⟨D, A, S⟩ := by
  rw [evaluate_eq, evaluate_eq]
  intro E hE
  obtain ⟨hEX, v, hv, hm⟩ := mem_table.mp hE
  exact mem_table.mpr ⟨hEX, v, h hv, hm⟩

private theorem evaluate_safeStarts_subset (X : Finset G) (U : Finset (Finset G))
    (c : Colouring G) : evaluate X ⟨c.1, c.2, safeStarts X U c⟩ ⊆ U := by
  rw [evaluate_eq]
  intro E hE
  obtain ⟨hEX, v, hv, hm⟩ := mem_table.mp hE
  apply (mem_filter.mp hv).2
  rw [evaluate_eq]
  exact mem_table.mpr ⟨hEX, v, mem_singleton_self v, hm⟩

/-- Retain all feasible starts for full searches and exactly the safe starts otherwise. -/
def prunedDescription (X : Finset G) (b : Bool) (U : Finset (Finset G))
    (c : Colouring G) : Description G :=
  ⟨c.1, c.2, if b then fits X c.1 else safeStarts X U c⟩

/-- Keep at most one description for each placed colouring. The two tests discard
empty sets of starts and full searches that accept a negative row. -/
def prunedDescriptions (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    Finset (Description G) :=
  ((placedColourings X).image (prunedDescription X b U)).filter fun d =>
    d.2.2.Nonempty ∧ evaluate X d ⊆ U

def prunedTables (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    Finset (Finset (Finset G)) :=
  (prunedDescriptions X b U).image (evaluate X)

theorem prunedDescriptions_card_le (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    (prunedDescriptions X b U).card ≤ 3 ^ X.card - 1 := by
  unfold prunedDescriptions
  exact (card_filter_le _ _).trans (card_image_le.trans_eq (placedColourings_card X))

theorem prunedTables_card_le (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    (prunedTables X b U).card ≤ 3 ^ X.card - 1 :=
  card_image_le.trans (prunedDescriptions_card_le X b U)

theorem prunedTables_subset_eligible : prunedTables X b U ⊆ eligibleTables X b U := by
  intro F hF
  obtain ⟨d, hd, rfl⟩ := mem_image.mp hF
  obtain ⟨hcand, hn, hs⟩ := mem_filter.mp hd
  obtain ⟨c, hc, rfl⟩ := mem_image.mp hcand
  obtain ⟨hD, hA⟩ := mem_sigma.mp hc
  refine mem_filter.mpr ⟨?_, hs⟩
  rw [← tables_from_descriptions]
  refine mem_image_of_mem _ (mem_descriptions.mpr ⟨hD, hA, ?_⟩)
  cases b
  · exact mem_subsets.mpr ⟨hn, fun _ hv => (mem_filter.mp hv).1⟩
  · exact mem_singleton_self _

/-- Every eligible rule can be replaced by an eligible pruned rule accepting
all rows it accepted. For full searches the replacement is the original table. -/
theorem eligible_dominated {F : Finset (Finset G)} (hF : F ∈ eligibleTables X b U) :
    ∃ R ∈ prunedTables X b U, F ⊆ R := by
  obtain ⟨hr, hu⟩ := mem_filter.mp hF
  rw [← tables_from_descriptions] at hr
  obtain ⟨⟨D, A, T⟩, hd, rfl⟩ := mem_image.mp hr
  obtain ⟨hD, hA, hT⟩ := mem_descriptions.mp hd
  let c : Colouring G := ⟨D, A⟩
  let d := prunedDescription X b U c
  have hc : c ∈ placedColourings X := mem_sigma.mpr ⟨hD, hA⟩
  suffices d.2.2.Nonempty ∧ evaluate X d ⊆ U ∧ T ⊆ d.2.2 by
    refine ⟨evaluate X d, mem_image_of_mem _ (mem_filter.mpr
      ⟨mem_image_of_mem _ hc, this.1, this.2.1⟩), ?_⟩
    exact evaluate_mono_starts X D A this.2.2
  cases b
  · obtain ⟨hn, ht⟩ := mem_subsets.mp hT
    have H : T ⊆ safeStarts X U c := by
      intro v hv
      refine mem_filter.mpr ⟨ht hv, ?_⟩
      exact (evaluate_mono_starts X D A (singleton_subset_iff.mpr hv)).trans hu
    exact ⟨hn.mono H, evaluate_safeStarts_subset X U c, H⟩
  · have eq : T = fits X D := mem_singleton.mp hT
    subst T
    have hn : (fits X D).Nonempty :=
      ⟨0, (fits_iff (mem_subsets.mp hD).1).mpr (by simpa using (mem_subsets.mp hD).2)⟩
    exact ⟨hn, hu, Subset.rfl⟩

/-- Replacing rules and identifying duplicate replacements cannot increase the size of a cover. -/
theorem exactCover_prune {O : Finset (Finset (Finset G))} (hO : ExactCover X b U O) :
    ∃ P, P ⊆ prunedTables X b U ∧ ExactCover X b U P ∧ P.card ≤ O.card := by
  classical
  obtain ⟨hE, hC⟩ := exactCover_iff.mp hO
  have h (S : O) := eligible_dominated (hE S.property)
  let replacement (S : O) := Classical.choose (h S)
  let P := O.attach.image replacement
  have hp : P ⊆ prunedTables X b U := by
    intro R hr
    obtain ⟨S, _, rfl⟩ := mem_image.mp hr
    exact (Classical.choose_spec (h S)).1
  refine ⟨P, hp, exactCover_iff.mpr ⟨hp.trans prunedTables_subset_eligible, ?_⟩,
    card_image_le.trans_eq card_attach⟩
  intro E he
  obtain ⟨S, hs, hES⟩ := hC E he
  let s : O := ⟨S, hs⟩
  exact ⟨replacement s, mem_image_of_mem _ (mem_attach O s),
    (Classical.choose_spec (h s)).2 hES⟩

/-- For every budget, a valid exact cover exists if and only if a cover
of at most that size exists among the pruned tables. -/
theorem pruned_budget_iff (k : ℕ) :
    (∃ O, ExactCover X b U O ∧ O.card ≤ k) ↔
      ∃ P, P ⊆ prunedTables X b U ∧ Covers P U ∧ P.card ≤ k := by
  constructor
  · rintro ⟨O, hO, hk⟩
    obtain ⟨P, hp, he, hle⟩ := exactCover_prune hO
    exact ⟨P, hp, (exactCover_iff.mp he).2, hle.trans hk⟩
  · rintro ⟨P, hp, hc, hk⟩
    exact ⟨P, exactCover_iff.mpr ⟨hp.trans prunedTables_subset_eligible, hc⟩, hk⟩

/-- On a nonempty anchored window the pruned candidates attain the original optimum. -/
theorem pruned_optimum_exists (o : Anchor G) (hX : X.Nonempty) (hU : U ⊆ X.powerset) :
    ∃ P, P ⊆ prunedTables X b U ∧ ExactCover X b U P ∧
      ∀ O, ExactCover X b U O → P.card ≤ O.card := by
  obtain ⟨O, hO, hmin⟩ := optimum_exists (b := b) o hX hU
  obtain ⟨P, hp, he, hle⟩ := exactCover_prune hO
  exact ⟨P, hp, he, fun Q hQ => hle.trans (hmin Q hQ)⟩

end Grid.GreedyCover
