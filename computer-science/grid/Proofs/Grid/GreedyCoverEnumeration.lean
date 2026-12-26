import Grid.GreedyCoverMain

namespace Grid.GreedyCover
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {U : Finset (Finset G)} {b : Bool}

abbrev Description (G : Type) := Σ _ : Finset G, Finset G × Finset G

/-- All placed masks, their black subsets, and their chosen sets of starts. -/
def descriptions (X : Finset G) (b : Bool) : Finset (Description G) :=
  (subsets X).sigma fun D => D.powerset ×ˢ choices X D b

theorem mem_descriptions {d : Description G} :
    d ∈ descriptions X b ↔ d.1 ∈ subsets X ∧
      d.2.1 ∈ d.1.powerset ∧ d.2.2 ∈ choices X d.1 b := by
  simp [descriptions]

theorem descriptions_card (X : Finset G) (b : Bool) :
    (descriptions X b).card = placedCount X b := by
  simp [descriptions, placedCount, card_sigma, card_product]

/-- At most n prescribed cells and n starts per generated rule description. -/
theorem description_bounds {d : Description G} (hd : d ∈ descriptions X b) :
    d.1.card ≤ X.card ∧ d.2.2.card ≤ X.card := by
  obtain ⟨hD, _, hT⟩ := mem_descriptions.mp hd
  refine ⟨card_le_card (mem_subsets.mp hD).2, ?_⟩
  have ht : d.2.2 ⊆ fits X d.1 := by
    cases b
    · exact (mem_subsets.mp hT).2
    · have eq := mem_singleton.mp hT
      exact eq.symm ▸ Subset.rfl
  exact (card_le_card ht).trans (feasible_shift_count (mem_subsets.mp hD).1)

/-- Evaluate a placed description by testing all its starts on each row. -/
def evaluate (X : Finset G) (d : Description G) : Finset (Finset G) :=
  X.powerset.filter fun E => (d.2.2.filter fun v =>
    shift d.2.1 v ⊆ E ∧ Disjoint (shift (d.1 \ d.2.1) v) E).Nonempty

theorem evaluate_eq (X : Finset G) (d : Description G) :
    evaluate X d = table X d.2.1 (d.1 \ d.2.1) d.2.2 := by
  ext E
  simp [evaluate, Search, Matches, Finset.Nonempty, and_assoc]

theorem tables_from_descriptions (X : Finset G) (b : Bool) :
    (descriptions X b).image (evaluate X) = ruleTables X b := by
  rw [← placed_tables_eq_rules, placedTables]
  ext F
  rw [mem_image, mem_biUnion]
  constructor
  · rintro ⟨d, hd, rfl⟩
    obtain ⟨hD, hA, hT⟩ := mem_descriptions.mp hd
    exact ⟨d.1, hD, mem_image.mpr ⟨d.2, mem_product.mpr ⟨hA, hT⟩, (evaluate_eq X d).symm⟩⟩
  · rintro ⟨D, hD, hF⟩
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hF
    exact ⟨⟨D, a⟩, mem_descriptions.mpr ⟨hD, (mem_product.mp ha).1, (mem_product.mp ha).2⟩,
      evaluate_eq X ⟨D, a⟩⟩

/-- Keep duplicates in the evaluated list. Filtering accepts exactly the rules usable in a cover. -/
noncomputable def eligibleList (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    List (Finset (Finset G)) :=
  ((descriptions X b).toList.map (evaluate X)).filter fun F => decide (F ⊆ U)

theorem mem_eligibleList {F : Finset (Finset G)} :
    F ∈ eligibleList X b U ↔ F ∈ eligibleTables X b U := by
  rw [eligibleList, List.mem_filter, eligibleTables, mem_filter, ← tables_from_descriptions]
  simp [List.mem_map, mem_image, mem_toList]

theorem eligibleList_length_le (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    (eligibleList X b U).length ≤ placedCount X b := by
  unfold eligibleList
  exact (List.length_filter_le _ _).trans_eq (by rw [List.length_map, length_toList, descriptions_card])

noncomputable def enumeratedPlan (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    List (Finset (Finset G)) :=
  run (eligibleList X b U) U.card U

end Grid.GreedyCover
