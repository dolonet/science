import Grid.RowAddress
import Grid.RowBridgeTerm

/-! No change in polarity, literal multiplicity or row order when the
signed stream is represented as a cell directory. -/
namespace Grid.RowTransfer
open Finset Complexity.Row Complexity.Stream
open BudgetVerify (rowEmbedding)
open Succinct
open Isolation (Term)
variable {n B : ℕ}


variable {xs : List Record}

theorem side_length (n : ℕ) (s : Bool) (t : RawTerm) (h : ∀ a ∈ t, a.2 < n) :
    (RowBridge.side n s t).length = (t.filter (fun a => a.1 == s)).length := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    have hh := h a (by simp)
    have ht := ih (fun x hx => h _ (by simp [hx]))
    by_cases e : a.1 = s <;> simp [RowBridge.side,e,hh] at ht ⊢ <;> exact ht

theorem counts (n : ℕ) (f : File) (b : Block) (s : Bool)
    (h : ∀ a ∈ rawTerm f b, a.2 < n) :
    (RowBridge.side n s (rawTerm f b)).length =
      (if s then b.pos.length else b.neg.length) := by
  have hh (l : List Expr) (a : Bool) :
      ((l.map fun x => (a, x.eval f)).filter (fun x => x.1 == s)).length =
        if a = s then l.length else 0 := by
    induction l with
    | nil => simp
    | cons e l ih => cases s <;> cases a <;> simp_all
  rw [side_length _ _ _ h,rawTerm,List.filter_append,List.length_append,hh,hh]
  cases s <;> simp

theorem raw_syntax {p q w : ℕ} (h : References n xs) (hs : Syntax p q w xs) :
    ∀ t ∈ RowBridge.rows n xs,
      t.1.length ≤ p ∧ t.2.length ≤ q ∧ t.1.length + t.2.length ≤ w := by
  intro t ht
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp ht
  have H := h _ ha
  obtain ⟨r,hr,hb⟩ := List.mem_bind.mp ha
  obtain ⟨b,hcode,rfl⟩ := List.mem_map.mp hb
  simp only [RowBridge.row,counts n r.2 b _ H]
  exact hs r hr b hcode

theorem raw_transfer (h : References n xs) :
    rowFormula (RowBridge.rows n xs) = (tape xs).toFinset :=
  congrArg List.toFinset (RowBridge.rowsAsCubes n xs h)

end Grid.RowTransfer
