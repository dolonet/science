import Grid.GreedyRunPlan

/-! Printing placed rules as consecutive verifier records. The printer
charges list reads and writes explicitly. Its field charge accounts for
mixed-radix indexing and comparisons of coordinate vectors. -/
namespace Grid.GreedyRun
open Finset Verifier Verifier.Loop BudgetVerify GreedyCover
open Complexity.CookTableau

def recordBit (x : Box) (d : Description (Point x)) : Slot (volume x.h) → Bool
  | .inl i => decide (coords x.h i.val ∈ d.2.1)
  | .inr (.inl i) => decide (coords x.h i.val ∈ d.1 \ d.2.1)
  | .inr (.inr (i,j)) => decide (coords x.h i.val - coords x.h j.val ∈ d.2.2)

theorem recordBit_eq (x : Box) (d : Description (Point x)) :
    recordBit x d = writeCode (screen x.h) (code d) ∘ (layout x.sides_positive).slot := by
  funext s
  rcases s with i|i|⟨i,j⟩ <;> rfl

def fieldCharge (x : Box) : ℕ :=
  16*(volume x.h+1)^2*(x.sides.length+1)^2

def printPlan (x : Box) (ds : List (Description (Point x))) : Scan (List Bool) :=
  Scan.each (ds.length*stride (volume x.h)) fun i =>
    let p := (BudgetVerify.address (volume x.h) ds.length).symm i
    let entry := Scan.get ds p.1
    ⟨[recordBit x entry.value p.2],entry.visits+fieldCharge x⟩

private theorem bind_singleton {α β : Type} (f : α → β) (xs : List α) :
    xs.bind (fun x => [f x]) = xs.map f := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

@[simp] theorem printPlan_value (x : Box) (ds : List (Description (Point x))) :
    (printPlan x ds).value = printEvidence (fun i j => recordBit x (ds.get i) j) := by
  simp only [printPlan,Scan.each_value,Scan.get_value,bind_singleton,printEvidence,List.ofFn_eq_map]

theorem printPlan_visits (x : Box) (ds : List (Description (Point x))) :
    (printPlan x ds).visits ≤
      ds.length*stride (volume x.h)*(ds.length+fieldCharge x+5)+2 := by
  unfold printPlan
  have h := Scan.each_visits (ds.length*stride (volume x.h))
    (fun i => let p := (BudgetVerify.address (volume x.h) ds.length).symm i
              let entry := Scan.get ds p.1
              ⟨[recordBit x entry.value p.2],entry.visits+fieldCharge x⟩)
    (ds.length+1+fieldCharge x) 1 ?_
  · have he : ds.length+1+fieldCharge x+1+3 = ds.length+fieldCharge x+5 := by omega
    rwa [he] at h
  · intro i
    exact ⟨Nat.add_le_add_right (Scan.get_visits _ _) _,le_rfl⟩

end Grid.GreedyRun
