import Grid.GreedySerialCore

namespace Grid.GreedyCover
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {xs : List G} {b : Bool} {U : RuleTable G}

/-- A returned description has a nonempty disjoint mask and valid placements,
with all feasible placements precisely in the full-search mode. -/
theorem description_valid {d : Description G} (h : d ∈ descriptionList xs b) :
    Valid xs.toFinset d.2.1 (d.1 \ d.2.1) d.2.2 ∧
      (b = true → d.2.2 = fits xs.toFinset d.1) := by
  obtain ⟨hD, hA, hT⟩ := mem_descriptions.mp (mem_descriptionList.mp h)
  obtain ⟨hne, hsub⟩ := mem_subsets.mp hD
  have he := union_sdiff_of_subset (mem_powerset.mp hA)
  have htFull : b = true → d.2.2 = fits xs.toFinset d.1 := by
    intro hb
    subst b
    exact mem_singleton.mp hT
  have hT' : d.2.2.Nonempty ∧ d.2.2 ⊆ fits xs.toFinset d.1 := by
    cases b
    · exact mem_subsets.mp hT
    · rw [htFull rfl]
      exact ⟨⟨0, (fits_iff hne).mpr (by simpa using hsub)⟩, Subset.rfl⟩
  refine ⟨⟨disjoint_sdiff, he.symm ▸ hne, hT'.1, ?_⟩, htFull⟩
  intro v hv
  rw [he]
  exact (fits_iff hne).mp (hT'.2 hv)

theorem mem_taggedRules {d : Description G} {F : RuleTable G} :
    (d, F) ∈ taggedRules xs b ↔ d ∈ descriptionList xs b ∧ evaluate xs.toFinset d = F := by
  rw [taggedRules, List.mem_map]
  constructor
  · rintro ⟨e, he, same⟩
    cases same
    exact ⟨he, rfl⟩
  · rintro ⟨hd, he⟩
    exact ⟨d, hd, by rw [he]⟩

theorem serialized_candidates {d : Description G}
    (h : d ∈ serializedPlan xs b U) : d ∈ descriptionList xs b := by
  unfold serializedPlan at h
  split at h
  · simp at h
  · obtain ⟨F, _, ht⟩ := restored_provenance h
    exact (mem_taggedRules.mp ht).1

private theorem plan_in_candidateList (o : Anchor G) (hX : xs.toFinset.Nonempty)
    (hU : U ⊆ xs.toFinset.powerset) :
    ∀ F ∈ executablePlan xs b U, F ∈ candidateList xs b U := by
  obtain ⟨O, hO⟩ := exactCover_exists (b := b) o hX hU
  obtain ⟨hO, hc⟩ := exactCover_iff.mp hO
  exact (run_bound (candidateList xs b U) O (fun F hF => mem_candidateList.mpr (hO hF))
    U.card U le_rfl hc).1

private theorem has_cached_description {F : RuleTable G} (h : F ∈ candidateList xs b U) :
    ∃ d, (d, F) ∈ taggedRules xs b := by
  rw [← cachedCandidates_eq, cachedCandidates, List.mem_filter, List.mem_map] at h
  obtain ⟨⟨⟨d, T⟩, hh, he⟩, _⟩ := h
  change T = F at he
  exact ⟨d, he ▸ hh⟩

/-- Looking up descriptions preserves the entire greedy output in its original order. -/
theorem serialized_evaluation (o : Anchor G) (hX : xs.toFinset.Nonempty)
    (hU : U ⊆ xs.toFinset.powerset) :
    (serializedPlan xs b U).map (evaluate xs.toFinset) = executablePlan xs b U := by
  by_cases hu : U = ∅
  · subst U
    simp [serialized_empty, executable_plan_empty]
  · rw [serializedPlan, if_neg hu]
    dsimp only
    rw [cachedCandidates_eq]
    change (restoreDescriptions (taggedRules xs b) (executablePlan xs b U)).map
      (evaluate xs.toFinset) = executablePlan xs b U
    exact restore_evaluation (fun _ _ h => (mem_taggedRules.mp h).2)
      (fun F hF => has_cached_description (plan_in_candidateList o hX hU F hF))

theorem serialized_length (o : Anchor G) (hX : xs.toFinset.Nonempty)
    (hU : U ⊆ xs.toFinset.powerset) :
    (serializedPlan xs b U).length = (executablePlan xs b U).length := by
  rw [← List.length_map (serializedPlan xs b U) (evaluate xs.toFinset),
    serialized_evaluation o hX hU]

theorem serialized_approximation (o : Anchor G) (hX : xs.toFinset.Nonempty)
    (hU : U ⊆ xs.toFinset.powerset) :
    ∃ O, ExactCover xs.toFinset b U O ∧
      (∀ P, ExactCover xs.toFinset b U P → O.card ≤ P.card) ∧
      (∀ d ∈ serializedPlan xs b U,
        Valid xs.toFinset d.2.1 (d.1 \ d.2.1) d.2.2 ∧
          (b = true → d.2.2 = fits xs.toFinset d.1) ∧
          d.1.card ≤ xs.toFinset.card ∧ d.2.2.card ≤ xs.toFinset.card) ∧
      (∀ E, E ∈ U ↔ ∃ d ∈ serializedPlan xs b U, E ⊆ xs.toFinset ∧
        Search d.2.1 (d.1 \ d.2.1) d.2.2 E) ∧
      (serializedPlan xs b U).length ≤ U.card ∧
      ((serializedPlan xs b U).length : ℝ) ≤
        O.card * (1 + (xs.toFinset.card : ℝ) * Real.log 2) := by
  obtain ⟨O, hO, hmin, _, hcover, hlen, hcost⟩ := executable_approximation (b := b) o hX hU
  refine ⟨O, hO, hmin, ?_, ?_, ?_, ?_⟩
  · intro d hd
    have hh := serialized_candidates hd
    obtain ⟨hv, hf⟩ := description_valid hh
    exact ⟨hv, hf, description_bounds (mem_descriptionList.mp hh)⟩
  · intro E
    rw [hcover, ← serialized_evaluation o hX hU]
    constructor
    · rintro ⟨F, hF, hE⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hF
      rw [evaluate_eq] at hE
      exact ⟨d, hd, mem_table.mp hE⟩
    · rintro ⟨d, hd, hE⟩
      refine ⟨evaluate xs.toFinset d, List.mem_map.mpr ⟨d, hd, rfl⟩, ?_⟩
      rw [evaluate_eq]
      exact mem_table.mpr hE
  · simpa only [serialized_length o hX hU] using hlen
  · simpa only [serialized_length o hX hU] using hcost

end Grid.GreedyCover
