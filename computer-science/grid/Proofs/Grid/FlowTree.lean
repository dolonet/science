import Grid.NumericRaw

/-! Positive control with a separate request at each visit to a
comparison. A request returns a single bit. Neither a witness nor an
answer table belongs to the continuation. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}

inductive Flow (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) : ℕ → Type
  | test {i} (p : Plan X B i) : Flow X l i
  | ask (r : Reg X l) (f : Family) : Flow X l 1
  | branch {i j} (both : Bool) (p : Flow X l i) (q : Flow X l j) : Flow X l (max i j + 1)
  | loop {i m} (f : Fold) (h : m ≤ B) (p : Fin m → Flow X l i) : Flow X l (i+1)
  | lift {i j} (h : i ≤ j) (p : Flow X l i) : Flow X l j

def combine (w x y : Bool) := if w then x && y else x || y

def Flow.fixed (D : Tape X l) (u : Leaf X l) : {i : ℕ} → Flow X l i → Bool
  | _, .test p => p.answer D
  | _, .ask r f => u r f
  | _, .branch w p q => combine w (p.fixed D u) (q.fixed D u)
  | _, .loop f _ p => vote f (rangeAll _) (fun t => (p t).fixed D u)
  | _, .lift _ p => p.fixed D u

def Flow.visits : {i : ℕ} → Flow X l i → ℕ
  | _, .test p => p.nodes
  | _, .ask .. => 1
  | _, .branch _ p q => 1+p.visits+q.visits
  | _, .loop _ _ p => 1+∑ t, (p t).visits
  | _, .lift _ p => p.visits

def Flow.calls : {i : ℕ} → Flow X l i → ℕ
  | _, .test _ => 0
  | _, .ask .. => 1
  | _, .branch _ p q => p.calls+q.calls
  | _, .loop _ _ p => ∑ t, (p t).calls
  | _, .lift _ p => p.calls

def Flow.depth : {i : ℕ} → Flow X l i → ℕ
  | _, .test p => p.live
  | _, .ask .. => 1
  | _, .branch _ p q => max p.depth q.depth + 1
  | _, .loop _ _ p => (univ.sup (fun t => (p t).depth))+1
  | _, .lift _ p => p.depth

theorem Flow.bounds (p : Flow X l i) :
    p.depth ≤ i ∧ p.calls ≤ p.visits ∧ p.visits ≤ (B+4)^i := by
  induction p with
  | test p => exact ⟨live_le p,Nat.zero_le _,nodes_le p⟩
  | ask _ _ => exact ⟨le_rfl,le_rfl,Nat.one_le_pow _ _ (by omega)⟩
  | branch _ _ _ a c =>
    refine ⟨Nat.succ_le_succ (max_le_max a.1 c.1),?_,branch_bound (by omega) a.2.2 c.2.2⟩
    exact Nat.add_le_add (a.2.1.trans (Nat.le_add_left _ _)) c.2.1
  | @loop i m f h p ih =>
    refine ⟨Nat.succ_le_succ (Finset.sup_le (fun t _ => (ih t).1)),?_,?_⟩
    · exact (sum_le_sum (fun t _ => (ih t).2.1)).trans (Nat.le_add_left _ _)
    · have hh := Finset.sum_le_card_nsmul (univ : Finset (Fin m)) (fun t => (p t).visits)
        ((B+4)^i) (fun t _ => (ih t).2.2)
      rw [card_univ,Fintype.card_fin,smul_eq_mul] at hh
      have hn := Nat.one_le_pow i (B+4) (by omega)
      have := Nat.mul_le_mul_right ((B+4)^i) h
      rw [Flow.visits,pow_succ,mul_comm _ (B+4),Nat.add_mul]
      omega
  | lift h _ ih => exact ⟨ih.1.trans h,ih.2.1,ih.2.2.trans (Nat.pow_le_pow_right (by omega) h)⟩

end Grid.Physical
