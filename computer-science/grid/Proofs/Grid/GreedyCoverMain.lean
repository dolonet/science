import Grid.GreedyCoverFamilies

namespace Grid.GreedyCover
open Finset
variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {U : Finset (Finset G)} {b : Bool}

noncomputable def eligibleTables (X : Finset G) (b : Bool) (U : Finset (Finset G)) :=
  (ruleTables X b).filter (· ⊆ U)

/-- Greedy covering by actual full or specified-start search tables. -/
noncomputable def searchPlan (X : Finset G) (b : Bool) (U : Finset (Finset G)) :
    List (Finset (Finset G)) :=
  run (eligibleTables X b U).toList U.card U

def ExactCover (X : Finset G) (b : Bool) (U : Finset (Finset G))
    (O : Finset (Finset (Finset G))) : Prop :=
  O ⊆ ruleTables X b ∧ O.biUnion id = U

theorem exactCover_iff {O : Finset (Finset (Finset G))} :
    ExactCover X b U O ↔ O ⊆ eligibleTables X b U ∧ Covers O U := by
  constructor
  · rintro ⟨hO, he⟩
    refine ⟨fun S hS => mem_filter.mpr ⟨hO hS, ?_⟩, ?_⟩
    · intro E hE
      exact he ▸ mem_biUnion.mpr ⟨S, hS, hE⟩
    · intro E hE
      simpa only [id_eq] using mem_biUnion.mp (he.symm ▸ hE)
  · rintro ⟨hO, hc⟩
    refine ⟨fun S hS => (mem_filter.mp (hO hS)).1, ?_⟩
    ext E
    rw [mem_biUnion]
    exact ⟨fun ⟨S, hS, hE⟩ => (mem_filter.mp (hO hS)).2 hE, hc E⟩

theorem exactCover_exists (o : Anchor G) (hX : X.Nonempty) (hU : U ⊆ X.powerset) :
    ∃ O, ExactCover X b U O := by
  let O := U.image (fun E => ({E} : Finset (Finset G)))
  refine ⟨O, exactCover_iff.mpr ⟨?_, ?_⟩⟩
  · intro F hF
    obtain ⟨E, hE, rfl⟩ := mem_image.mp hF
    exact mem_filter.mpr ⟨singleton_rule o hX (mem_powerset.mp (hU hE)) b,
      singleton_subset_iff.mpr hE⟩
  · intro E hE
    exact ⟨{E}, mem_image_of_mem _ hE, mem_singleton_self E⟩

theorem optimum_exists (o : Anchor G) (hX : X.Nonempty) (hU : U ⊆ X.powerset) :
    ∃ O, ExactCover X b U O ∧ ∀ P, ExactCover X b U P → O.card ≤ P.card := by
  classical
  let C := (eligibleTables X b U).powerset.filter (fun O => Covers O U)
  have covers (O : Finset (Finset (Finset G))) : O ∈ C ↔ ExactCover X b U O := by
    simpa [C] using exactCover_iff.symm
  obtain ⟨O, he⟩ := exactCover_exists (b := b) o hX hU
  obtain ⟨P, hp, imin⟩ := exists_min_image C card ⟨O, (covers O).mpr he⟩
  exact ⟨P, (covers P).mp hp, fun Q hQ => imin Q ((covers Q).mpr hQ)⟩

theorem searchPlan_empty (X : Finset G) (b : Bool) : searchPlan X b ∅ = [] :=
  run_empty _ _

theorem zero_optimum_iff :
    ExactCover X b U ∅ ↔ U = ∅ := by
  simp [ExactCover, eq_comm]

/-- Comparison with any exact cover of positive rows by valid search tables. -/
theorem run_against_tables (C : List (Finset (Finset G)))
    (hList : ∀ S, S ∈ C ↔ S ∈ eligibleTables X b U) {O : Finset (Finset (Finset G))}
    (hU : U ⊆ X.powerset) (hO : ExactCover X b U O) :
    (∀ S ∈ run C U.card U, S ∈ ruleTables X b ∧ S ⊆ U) ∧
    (∀ E, E ∈ U ↔ ∃ S ∈ run C U.card U, E ∈ S) ∧
    (run C U.card U).length ≤ U.card ∧
    ((run C U.card U).length : ℝ) ≤ O.card * (1 + (X.card : ℝ) * Real.log 2) := by
  obtain ⟨hC, cover⟩ := exactCover_iff.mp hO
  have hc : ∀ S ∈ O, S ∈ C := fun S hS => (hList S).mpr (hC hS)
  obtain ⟨good, covers, leng, cost⟩ := run_bound C O hc U.card U le_rfl cover
  refine ⟨fun S hS => mem_filter.mp ((hList S).mp (good S hS)), fun E => ?_, leng, ?_⟩
  · exact ⟨covers E, fun ⟨S, hS, he⟩ => (mem_filter.mp ((hList S).mp (good S hS))).2 he⟩
  · by_cases h0 : U = ∅
    · subst U
      rw [run_empty]
      simp only [List.length_nil, Nat.cast_zero]
      exact mul_nonneg (Nat.cast_nonneg _) (by positivity)
    · have hpos : (0 : ℝ) < U.card := by
        exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr h0)
      have bound : (U.card : ℝ) ≤ (2 : ℝ) ^ X.card := by
        have := card_le_card hU
        rw [card_powerset] at this
        exact_mod_cast this
      have hlog := Real.log_le_log hpos bound
      rw [Real.log_pow] at hlog
      have hhr := (harmonic_le_one_add_log U.card).trans (add_le_add_left hlog 1)
      have ecost : ((run C U.card U).length : ℝ) ≤ O.card * (harmonic U.card : ℝ) := by
        have hr := (Rat.cast_le (K := ℝ)).mpr cost
        simpa using hr
      exact ecost.trans (mul_le_mul_of_nonneg_left hhr (Nat.cast_nonneg _))

theorem searchPlan_against {O : Finset (Finset (Finset G))}
    (hU : U ⊆ X.powerset) (hO : ExactCover X b U O) :
    (∀ S ∈ searchPlan X b U, S ∈ ruleTables X b ∧ S ⊆ U) ∧
    (∀ E, E ∈ U ↔ ∃ S ∈ searchPlan X b U, E ∈ S) ∧
    (searchPlan X b U).length ≤ U.card ∧
    ((searchPlan X b U).length : ℝ) ≤ O.card * (1 + (X.card : ℝ) * Real.log 2) :=
  run_against_tables _ (fun _ => mem_toList) hU hO

/-- The factor 1 + n log 2 for the minimum number of full or specified-start searches. -/
theorem approximation_for_searches (o : Anchor G) (hX : X.Nonempty) (hU : U ⊆ X.powerset) :
    ∃ O, ExactCover X b U O ∧ (∀ P, ExactCover X b U P → O.card ≤ P.card) ∧
      (∀ S ∈ searchPlan X b U, S ∈ ruleTables X b ∧ S ⊆ U) ∧
      (∀ E, E ∈ U ↔ ∃ S ∈ searchPlan X b U, E ∈ S) ∧
      (searchPlan X b U).length ≤ U.card ∧
      ((searchPlan X b U).length : ℝ) ≤ O.card * (1 + (X.card : ℝ) * Real.log 2) := by
  obtain ⟨O, hO, hmin⟩ := optimum_exists (b := b) o hX hU
  exact ⟨O, hO, hmin, searchPlan_against hU hO⟩

end Grid.GreedyCover
