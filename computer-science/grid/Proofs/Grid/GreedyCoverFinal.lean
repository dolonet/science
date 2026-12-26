import Grid.GreedyCoverLists

namespace Grid.GreedyCover
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]
variable {xs : List G} {U : Finset (Finset G)} {b : Bool}

theorem executable_candidates_lt (hxs : xs.Nodup) :
    (descriptionList xs b).length < 6 ^ xs.length := by
  rw [descriptionList_length hxs, ← List.toFinset_card_of_nodup hxs]
  exact placed_count_lt _ _

theorem executable_plan_empty (xs : List G) (b : Bool) : executablePlan xs b ∅ = [] :=
  run_empty _ _

/-- Appendix E's upper bound for the executable enumerator and greedy rule selection. -/
theorem executable_approximation (o : Anchor G) (hX : xs.toFinset.Nonempty)
    (hU : U ⊆ xs.toFinset.powerset) :
    ∃ O, ExactCover xs.toFinset b U O ∧
      (∀ P, ExactCover xs.toFinset b U P → O.card ≤ P.card) ∧
      (∀ S ∈ executablePlan xs b U, S ∈ ruleTables xs.toFinset b ∧ S ⊆ U) ∧
      (∀ E, E ∈ U ↔ ∃ S ∈ executablePlan xs b U, E ∈ S) ∧
      (executablePlan xs b U).length ≤ U.card ∧
      ((executablePlan xs b U).length : ℝ) ≤
        O.card * (1 + (xs.toFinset.card : ℝ) * Real.log 2) := by
  obtain ⟨O, hO, hmin⟩ := optimum_exists (b := b) o hX hU
  exact ⟨O, hO, hmin, run_against_tables _ (fun _ => mem_candidateList) hU hO⟩

theorem executable_row_visits (hxs : xs.Nodup) (hU : U ⊆ xs.toFinset.powerset) :
    let L := xs.toFinset.powerset.card
    listRowVisits xs.toFinset b U (candidateList xs b U) ≤
      L ^ 3 * (L * L * L) + L ^ 3 * L + L * (L * (2 * L ^ 3 + 2) + 1) :=
  row_visits_polynomial hU (candidateList_length hxs b U)

/-- A preparation budget for explicitly listing masks, colours and starts, locating
translated cells by a scan of the window, and materializing rows. A cell
comparison or one arithmetic operation on a coordinate is one unit in this model. -/
def preparationVisits (X : Finset G) (b : Bool) : ℕ :=
  let n := X.card
  let L := X.powerset.card
  2 * L * (n + 1) + fitCellVisits X * (n + 1) +
    2 * (3 ^ n - 1) * (n + 1) +
    placedCount X b * (2 * (n + 1) + (n + 1) ^ 3 + 2 * L * (n + 1))

theorem preparation_polynomial (X : Finset G) (b : Bool) :
    let L := X.powerset.card
    preparationVisits X b ≤
      2 * L * (L + 1) + L ^ 3 * (L + 1) +
      2 * L ^ 2 * (L + 1) +
      L ^ 3 * (2 * (L + 1) + (L + 1) ^ 3 + 2 * L * (L + 1)) := by
  dsimp only [preparationVisits]
  let L := X.powerset.card
  have hn : X.card ≤ L := by
    dsimp [L]
    rw [card_powerset]
    exact (Nat.lt_two_pow X.card).le
  have hN := Nat.add_le_add_right hn 1
  have hfit : fitCellVisits X ≤ L ^ 3 := by
    apply (fit_cell_visits_bound X).trans
    rw [pow_succ, pow_two]
    exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn
  have hcolour : (3 : ℕ) ^ X.card - 1 ≤ L ^ 2 := by
    have le : (3 : ℕ) ^ X.card ≤ 4 ^ X.card :=
      pow_le_pow_left (by decide : 0 ≤ (3 : ℕ)) (by decide : (3 : ℕ) ≤ 4) _
    have he : (4 : ℕ) ^ X.card = L ^ 2 := by
      dsimp [L]
      rw [card_powerset, ← pow_mul, mul_comm X.card, pow_mul]
      norm_num
    exact (Nat.sub_le ..).trans (le.trans_eq he)
  have hc := placed_count_le_cube X b
  refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_) ?_
  · exact Nat.mul_le_mul_left _ hN
  · exact Nat.mul_le_mul hfit hN
  · exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hcolour) hN
  · exact Nat.mul_le_mul hc (Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ hN)
      (pow_le_pow_left (Nat.zero_le _) hN _)) (Nat.mul_le_mul_left _ hN))

end Grid.GreedyCover
