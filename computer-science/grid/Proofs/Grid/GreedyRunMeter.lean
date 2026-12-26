import Grid.GreedyRunCorrect

/-! From the input rectangle to the emitted bit stream. The setup charge
includes a sequential lookup for every input truth row. The three greedy
charges are the preparation, row-selection and provenance schedules.
The width multiplier budgets comparisons and coordinate arithmetic in
this list-and-word model. -/
namespace Grid.GreedyRun
open Finset Verifier Verifier.Loop BudgetVerify GreedyCover
open Complexity.CookTableau (Scan)

def prepCap (L : ℕ) : ℕ :=
  2*L*(L+1) + L^3*(L+1) + 2*L^2*(L+1) + L^3*(2*(L+1)+(L+1)^3+2*L*(L+1))

def selectCap (L : ℕ) : ℕ :=
  L^3*(L*L*L) + L^3*L + L*(L*(2*L^3+2)+1)

def widthCharge (d L : ℕ) : ℕ := 64*(d+1)^3*(L+1)^3

def planCharge (d L : ℕ) : ℕ :=
  widthCharge d L*(L*(L+L+3)+prepCap L+selectCap L+L^5+1)

theorem schedule_bound (x : Box) (full : Bool) :
    letI := vectorOrder x.sides.length
    let X := (cells x).toFinset
    let U := positiveRows x
    preparationVisits X full + listRowVisits X full U (candidateList (cells x) full U) +
      serializationRowVisits (cells x) full U ≤
      prepCap x.rows.length+selectCap x.rows.length+x.rows.length^5 := by
  letI := vectorOrder x.sides.length
  have hL : (cells x).toFinset.powerset.card = x.rows.length := by
    rw [card_powerset,plan_card,x.full_rows]
  have hp := preparation_polynomial (cells x).toFinset full
  have hg := executable_row_visits (b := full) (cells_nodup x) (positiveRows_subset x)
  have hs := serialization_polynomial (b := full) (Grid.axes (Fin x.sides.length))
    (cells_nodup x) (cells_nonempty x) (positiveRows_subset x)
  dsimp only at hp hg
  rw [hL] at hp hg hs
  exact Nat.add_le_add (Nat.add_le_add hp hg) hs

def runBox (x : Box) (full : Bool) : Scan (List Bool) :=
  let out := printPlan x (plan x full)
  ⟨out.value,planCharge x.sides.length x.rows.length+out.visits⟩

def run (full : Bool) (bits : List Bool) : Scan (Option (List Bool)) :=
  let parsed := rectMeter bits
  match parsed.1 with
  | none => ⟨none,parsed.2⟩
  | some x =>
    let out := runBox x full
    ⟨some out.value,parsed.2+out.visits⟩

theorem run_correct (full : Bool) {bits : List Bool} {x : Box} (h : readRect bits = some x) :
    ∃ out, (run full bits).value = some out ∧ PrintedApprox x full out := by
  refine ⟨(printPlan x (plan x full)).value,?_,printPlan_correct x full⟩
  simp [run,rectMeter_value,h,runBox]

theorem run_reject (full : Bool) {bits : List Bool} (h : readRect bits = none) :
    (run full bits).value = none := by
  simp [run,rectMeter_value,h]

end Grid.GreedyRun
