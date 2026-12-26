import Grid.RowTransferAgreement

/-! Syntactic widths of the signed writers before simplification.
An accidental repeated literal still counts towards these bounds. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}


open Complexity.Guard
variable {m k : ℕ}

def Widths (p q w : ℕ) (tag : Tag) :=
  ∀ t ∈ code tag, t.pos.length ≤ p ∧ t.neg.length ≤ q ∧ t.pos.length+t.neg.length ≤ w

def Syntax (p q w : ℕ) (xs : List Record) := ∀ x ∈ xs, Widths p q w x.1

theorem suffix {m k p q w : ℕ} (a : 1 ≤ p) (b : 1 ≤ q) (c : 2 ≤ w)
    (xs : List Record) (h : Syntax p q w xs) :
    Syntax p q w (preamble m k ++ xs) := by
  intro x hx
  rcases List.mem_append.mp hx with ht|ht
  · rcases List.mem_cons.mp ht with rfl|ht
    · simp [Widths,code,a,b,c,show 1 ≤ w by omega]
    · obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
      simp [Widths,code,a,b,c]
  · exact h x ht

theorem graph_widths (L : List (Fin m × Fin m)) (a b : Fin m) :
    Syntax 1 1 2 (recordsGraph L a b) := by
  apply suffix (by decide) (by decide) (by decide)
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · simp [Widths,code]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    simp [Widths,code]

theorem circuit_widths (p : Bool) (C : Circuit m) :
    Syntax (if p then 2 else 1) (if p then 1 else 2) 3 (recordsCircuit p C) := by
  apply suffix (by cases p <;> decide) (by cases p <;> decide) (by decide)
  intro x hx
  rcases List.mem_cons.mp hx with rfl|h
  · cases p <;> simp [Widths,code]
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp h
    cases C.gate j with
    | const v => cases v <;> cases p <;> simp [gateRecord,Widths,code]
    | _ => cases p <;> simp [gateRecord,Widths,code]

theorem formula_widths (A : Complexity.ThreeSAT.Formula m k) :
    Syntax 2 2 3 (recordsFormula A) := by
  apply suffix (by decide) (by decide) (by decide)
  intro x hx
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
  change Widths 2 2 3 (.clause (A j).1.2 (A j).2.1.2 (A j).2.2.2)
  cases (A j).1.2 <;> cases (A j).2.1.2 <;> cases (A j).2.2.2 <;> simp [Widths,code]

end Grid.RowTransfer
