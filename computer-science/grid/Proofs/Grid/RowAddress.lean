import Grid.RowTransferSyntax

/-! Address bounds for every signed literal. The argument works
even when a clause contains both signs of a variable. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}


open Complexity.Guard
variable {m k : ℕ}

def References (n : ℕ) (xs : List Record) :=
  ∀ t ∈ xs.bind rawRecord, ∀ a ∈ t, a.2 < n

theorem references_of {xs : List Record} {Q : Finset (Step m)}
    (he : (tape xs).toFinset = (Complexity.Guard.guarded Q).image place) :
    References (m+3) xs := by
  intro t ht a ha
  have hc : t.cube ∈ (tape xs).toFinset := by
    rw [← records_cube]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨t,ht,rfl⟩)
  rw [he] at hc
  obtain ⟨hp,hn⟩ := place_on Q _ hc
  apply idx_mem.mp
  cases h : a.1 with
  | true => exact hp (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨ha,h⟩,rfl⟩))
  | false => exact hn (List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨a,List.mem_filter.mpr ⟨ha,by simp [h]⟩,rfl⟩))

theorem graph_refs (L : List (Fin m × Fin m)) (a b : Fin m) :
    References (m+3) (recordsGraph L a b) := references_of (graph_tape L a b)

theorem circuit_refs (p : Bool) (C : Circuit m) :
    References (m+3) (recordsCircuit p C) := references_of (circuit_tape p C)

theorem formula_refs (A : Complexity.ThreeSAT.Formula m k) :
    References (m+k+3) (recordsFormula A) := references_of (formula_tape A)

end Grid.RowTransfer
