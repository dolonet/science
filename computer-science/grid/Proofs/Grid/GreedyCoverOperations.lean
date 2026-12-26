import Grid.GreedyCoverEnumeration

namespace Grid.GreedyCover
open Finset
variable {α : Type} [DecidableEq α]

/-- Number of score scans in one execution of best. Each score is a scan of rows
with two bit tests, and each candidate adds one comparison of scores. -/
def bestScans : List (Finset α) → ℕ
  | [] => 0
  | _ :: C => bestScans C + 2

theorem best_scans (C : List (Finset α)) : bestScans C = 2 * C.length := by
  induction C with
  | nil => rfl
  | cons _ C ih =>
    rw [bestScans, ih, List.length_cons, Nat.mul_succ]

/-- Score, emptiness and deletion scans along the actual greedy recursion. -/
def runScans (C : List (Finset α)) : ℕ → Finset α → ℕ
  | 0, _ => 0
  | fuel + 1, U =>
    if U = ∅ then 1 else bestScans C + 2 + runScans C fuel (U \ best U C)

theorem run_scans_bound (C : List (Finset α)) (fuel : ℕ) (U : Finset α) :
    runScans C fuel U ≤ fuel * (2 * C.length + 2) + 1 := by
  induction fuel generalizing U with
  | zero => simp [runScans]
  | succ fuel ih =>
    rw [runScans, best_scans, Nat.succ_mul fuel (2 * C.length + 2)]
    split
    · exact Nat.le_add_left _ _
    · have h := ih (U \ best U C)
      omega

variable {G : Type} [AddCommGroup G] [DecidableEq G]
variable {X : Finset G} {U : Finset (Finset G)} {b : Bool}

theorem description_literal_count {d : Description G} (hd : d ∈ descriptions X b) :
    d.2.1.card + (d.1 \ d.2.1).card = d.1.card := by
  rw [add_comm]
  exact card_sdiff_add_card_eq_card (mem_powerset.mp (mem_descriptions.mp hd).2.1)

/-- Mask-cell checks when testing candidates for feasible shifts.
One prescribed cell gives at most n shift candidates per mask. -/
def fitCellVisits (X : Finset G) : ℕ :=
  ∑ D ∈ subsets X, X.card * D.card

theorem fit_cell_visits_bound (X : Finset G) :
    fitCellVisits X ≤ X.powerset.card * X.card * X.card := by
  calc
    fitCellVisits X ≤ ∑ _D ∈ subsets X, X.card * X.card := by
      unfold fitCellVisits
      apply sum_le_sum
      intro D hD
      exact Nat.mul_le_mul_left _ (card_le_card (mem_subsets.mp hD).2)
    _ = (subsets X).card * (X.card * X.card) := sum_const_nat (fun _ _ => rfl)
    _ ≤ _ := by
      rw [mul_assoc]
      exact Nat.mul_le_mul_right _ (card_le_card (erase_subset _ _))

/-- Literal checks for evaluating all placed descriptions on all table rows.
An implementation may stop early at a failed literal or a successful start. -/
def literalVisits (X : Finset G) (b : Bool) : ℕ :=
  ∑ d ∈ descriptions X b, X.powerset.card * d.2.2.card * d.1.card

theorem literal_visits_bound (X : Finset G) (b : Bool) :
    literalVisits X b ≤ placedCount X b * (X.powerset.card * X.card * X.card) := by
  calc
    literalVisits X b ≤ ∑ _d ∈ descriptions X b, X.powerset.card * X.card * X.card := by
      unfold literalVisits
      apply sum_le_sum
      intro d hd
      obtain ⟨hD, hT⟩ := description_bounds hd
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ hT) hD
    _ = _ := by rw [sum_const_nat (fun _ _ => rfl), descriptions_card]

/-- Literal and row inspections in the bit-table schedule. The candidate
list is allowed to contain duplicate tables and is filtered for negative rows. -/
def listRowVisits (X : Finset G) (b : Bool) (U : Finset (Finset G))
    (C : List (Finset (Finset G))) : ℕ :=
  literalVisits X b + placedCount X b * X.powerset.card +
    X.powerset.card * runScans C U.card U

theorem list_row_visits_bound (hU : U ⊆ X.powerset)
    {C : List (Finset (Finset G))} (hc : C.length ≤ placedCount X b) :
    listRowVisits X b U C ≤
      placedCount X b * (X.powerset.card * X.card * X.card) +
      placedCount X b * X.powerset.card +
      X.powerset.card * (X.powerset.card * (2 * placedCount X b + 2) + 1) := by
  unfold listRowVisits
  apply Nat.add_le_add (Nat.add_le_add (literal_visits_bound X b) le_rfl)
  apply Nat.mul_le_mul_left
  apply (run_scans_bound _ _ _).trans
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul (card_le_card hU)
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hc) _

theorem placed_count_le_cube (X : Finset G) (b : Bool) :
    placedCount X b ≤ X.powerset.card ^ 3 := by
  calc
    placedCount X b ≤ 6 ^ X.card := (placed_count_lt X b).le
    _ ≤ 8 ^ X.card := pow_le_pow_left (by decide : 0 ≤ (6 : ℕ)) (by decide : (6 : ℕ) ≤ 8) _
    _ = X.powerset.card ^ 3 := by
      rw [card_powerset, ← pow_mul, mul_comm X.card, pow_mul]
      norm_num

/-- An explicit polynomial in the table size for literal and bit-row visits. -/
theorem row_visits_polynomial (hU : U ⊆ X.powerset)
    {C : List (Finset (Finset G))} (hc : C.length ≤ placedCount X b) :
    let L := X.powerset.card
    listRowVisits X b U C ≤ L ^ 3 * (L * L * L) + L ^ 3 * L + L * (L * (2 * L ^ 3 + 2) + 1) := by
  dsimp only
  apply (list_row_visits_bound hU hc).trans
  have hn : X.card ≤ X.powerset.card := by
    rw [card_powerset]
    exact (Nat.lt_two_pow X.card).le
  have hC := placed_count_le_cube X b
  apply Nat.add_le_add
  · exact Nat.add_le_add (Nat.mul_le_mul hC (Nat.mul_le_mul (Nat.mul_le_mul_left _ hn) hn))
      (Nat.mul_le_mul_right _ hC)
  · exact Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ hC) _)) _)

end Grid.GreedyCover
