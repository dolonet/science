import Grid.ThreeMatchingCost
import Grid.TripartiteTable

/-! A computable guarded truth-table evaluator, binary row list and budget
from the original 3-CNF, joined to the actual row-search theorem. -/
namespace Grid.ThreeMatching
open Complexity.ThreeSAT (Formula Sat)
variable {m k : ℕ}

def generatedRow (F : Formula m k) : Σ n : ℕ, (Complexity.Image n → Bool) × ℕ :=
  let g := Tripartite.generated blockPart (tripartiteSets (labelledEdges F)) (width F)
  ⟨g.1+2, (fun x => x 0 && x (Fin.last (g.1+1)) && g.2.1 (Complexity.inside x)), g.2.2⟩

def generatedRowBits (F : Formula m k) : List Bool :=
  let g := generatedRow F
  (List.finRange (2^g.1)).map fun r => g.2.1 (Tripartite.inputRow g.1 r)

theorem generated_row_search_reduction (F : Formula m k) (full : Bool) :
    let O := generatedRow F
    Sat F ↔ Certificate.Dictionary (Complexity.Row.cells O.1) full
      (Complexity.Row.rowTable (fun x => O.2.1 x = true)) O.2.2 := by
  let g := Tripartite.generated blockPart (tripartiteSets (labelledEdges F)) (width F)
  have he (x : Complexity.Image (g.1+2)) :
      ((generatedRow F).2.1 x = true) ↔
        Complexity.guarded (fun y => g.2.1 y = true) x := by
    simp [generatedRow, g, Complexity.guarded, Complexity.bothEnds, Bool.and_eq_true, and_assoc]
  have h := (tripartite_reduction F).trans
    (Tripartite.generated_row_search (tripartite (labelledEdges F)) (width F) full)
  have heq : (fun x => (generatedRow F).2.1 x = true) =
      Complexity.guarded (fun x => g.2.1 x = true) := funext fun x => propext (he x)
  dsimp only
  rw [heq]
  exact h

theorem generated_row_bounds (F : Formula m k) :
    (generatedRowBits F).length ≤ 1024*(max 1 (18*k*(k+1)))^6 ∧
      (generatedRow F).2.2 ≤ 6*k*(k+1)+256*(max 1 (18*k*(k+1)))^6 := by
  have hw := cover_universe_bound F
  have hp : (max 1 (3*width F))^6 ≤ (max 1 (18*k*(k+1)))^6 :=
    Nat.pow_le_pow_left (max_le_max le_rfl hw) 6
  have ht := Tripartite.guarded_generated_table_bound blockPart (tripartiteSets (labelledEdges F)) (width F)
  have hb := Tripartite.generated_budget_bound blockPart (tripartiteSets (labelledEdges F)) (width F)
  constructor
  · simp only [generatedRowBits,generatedRow,List.length_map,List.length_finRange]
    rw [Complexity.table_card] at ht
    exact ht.trans (Nat.mul_le_mul_left 1024 hp)
  · exact hb.trans (Nat.add_le_add (width_bound F) (Nat.mul_le_mul_left 256 hp))

end Grid.ThreeMatching
