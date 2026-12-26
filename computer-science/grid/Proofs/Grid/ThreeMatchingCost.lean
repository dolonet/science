import Grid.ThreeMatchingCover

/-! The matching can be emitted by scanning all labelled candidate triples.
The scan length, cover universe, and guarded truth-table size are polynomial
in the number of input clauses, even with unused declared variables. -/
namespace Grid.ThreeMatching
open Finset
open Complexity.ThreeSAT (Formula)
variable {m k : ℕ}

def scan (F : Formula m k) : Finset (Triple (width F)) :=
  univ.filter (fun t => Allowed F
    ((sideEquiv F).symm t.1) ((sideEquiv F).symm t.2.1) ((tokenEquiv F).symm t.2.2))

theorem scan_eq (F : Formula m k) : scan F = labelledEdges F := by
  ext t
  obtain ⟨x,y,z⟩ := t
  rw [scan,mem_filter,mem_labelledEdges]
  simp

theorem candidate_count (F : Formula m k) :
    (univ : Finset (Triple (width F))).card = (width F)^3 := by
  simp [Fintype.card_prod,pow_succ,mul_assoc]

theorem candidate_bound (F : Formula m k) :
    (univ : Finset (Triple (width F))).card ≤ (6*k*(k+1))^3 := by
  rw [candidate_count]
  exact Nat.pow_le_pow_left (width_bound F) 3

theorem cover_universe_bound (F : Formula m k) :
    3*width F ≤ 18*k*(k+1) := by
  calc
    _ ≤ 3*(6*k*(k+1)) := Nat.mul_le_mul_left 3 (width_bound F)
    _ = _ := by ring

theorem guarded_output_bound (F : Formula m k) :
    let O := Tripartite.output blockPart (tripartiteSets (labelledEdges F)) (width F)
    Fintype.card (Complexity.Image (O.1+2)) ≤ 1024*(max 1 (18*k*(k+1)))^6 ∧
      O.2.2 ≤ 6*k*(k+1)+256*(max 1 (18*k*(k+1)))^6 := by
  let O := Tripartite.output blockPart (tripartiteSets (labelledEdges F)) (width F)
  have hw := cover_universe_bound F
  have hp : (max 1 (3*width F))^6 ≤ (max 1 (18*k*(k+1)))^6 :=
    Nat.pow_le_pow_left (max_le_max le_rfl hw) 6
  have htable : Fintype.card (Complexity.Image O.1) ≤ 256*(max 1 (3*width F))^6 :=
    Tripartite.output_table_bound blockPart (tripartiteSets (labelledEdges F)) (width F)
  have hbudget : O.2.2 ≤ width F+256*(max 1 (3*width F))^6 :=
    Tripartite.output_budget_bound blockPart (tripartiteSets (labelledEdges F)) (width F)
  refine ⟨?_,hbudget.trans (Nat.add_le_add (width_bound F) (Nat.mul_le_mul_left 256 hp))⟩
  rw [Complexity.table_card,pow_add,show (2:ℕ)^2 = 4 by decide]
  rw [Complexity.table_card] at htable
  calc
    _ ≤ (256*(max 1 (3*width F))^6)*4 := Nat.mul_le_mul_right _ htable
    _ ≤ (256*(max 1 (18*k*(k+1)))^6)*4 :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hp)
    _ = _ := by ring

end Grid.ThreeMatching
