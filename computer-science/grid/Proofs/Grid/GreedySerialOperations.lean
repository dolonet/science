import Grid.GreedySerialResult

namespace Grid.GreedyCover
open Finset
variable {G : Type} [LinearOrderedAddCommGroup G]

/-- Number of cached-table equality tests in recoverDescription. -/
def recoveryComparisons (F : RuleTable G) : List (TaggedRule G) → ℕ
  | [] => 0
  | (_, T) :: C => if T = F then 1 else recoveryComparisons F C + 1

theorem recovery_comparisons_bound (F : RuleTable G) (C : List (TaggedRule G)) :
    recoveryComparisons F C ≤ C.length := by
  induction C with
  | nil => rfl
  | cons a C ih =>
    obtain ⟨d, T⟩ := a
    rw [recoveryComparisons, List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.add_le_add_right ih _

def restorationComparisons (C : List (TaggedRule G)) (P : List (RuleTable G)) : ℕ :=
  (P.map (fun F => recoveryComparisons F C)).sum

theorem restoration_comparisons_bound (C : List (TaggedRule G)) (P : List (RuleTable G)) :
    restorationComparisons C P ≤ P.length * C.length := by
  induction P with
  | nil => simp [restorationComparisons]
  | cons F P ih =>
    rw [restorationComparisons, List.map_cons, List.sum_cons, List.length_cons,
      Nat.succ_mul, add_comm (P.length * C.length)]
    exact Nat.add_le_add (recovery_comparisons_bound F C) ih

/-- At most one scan of all input rows per cached-table equality test. -/
def serializationRowVisits (xs : List G) (b : Bool) (U : RuleTable G) : ℕ :=
  if U = ∅ then 0 else
    let C := taggedRules xs b
    xs.toFinset.powerset.card * restorationComparisons C (run (cachedCandidates C U) U.card U)

theorem serialization_row_visits {xs : List G} {b : Bool} {U : RuleTable G}
    (o : Anchor G) (hxs : xs.Nodup) (hX : xs.toFinset.Nonempty)
    (hU : U ⊆ xs.toFinset.powerset) :
    serializationRowVisits xs b U ≤
      xs.toFinset.powerset.card * (U.card * placedCount xs.toFinset b) := by
  obtain ⟨_, _, _, _, _, hlen, _⟩ := executable_approximation (b := b) o hX hU
  by_cases he : U = ∅
  · simp [serializationRowVisits, he]
  · unfold serializationRowVisits
    rw [if_neg he]
    dsimp only
    rw [cachedCandidates_eq]
    change _ * restorationComparisons (taggedRules xs b) (executablePlan xs b U) ≤ _
    apply Nat.mul_le_mul_left
    apply (restoration_comparisons_bound _ _).trans
    apply Nat.mul_le_mul hlen
    rw [taggedRules, List.length_map, descriptionList_length hxs]

theorem serialization_polynomial {xs : List G} {b : Bool} {U : RuleTable G}
    (o : Anchor G) (hxs : xs.Nodup) (hX : xs.toFinset.Nonempty)
    (hU : U ⊆ xs.toFinset.powerset) :
    serializationRowVisits xs b U ≤ xs.toFinset.powerset.card ^ 5 := by
  apply (serialization_row_visits o hxs hX hU).trans
  have hc := placed_count_le_cube xs.toFinset b
  rw [show (5 : ℕ) = 1 + (1 + 3) by decide, pow_add, pow_add, pow_one]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (card_le_card hU) hc)

end Grid.GreedyCover
