import Grid.PhysicalQuery

/-! Compact control for nested address scans. A bounded loop calls a
body at one index at a time. Its continuation can inspect that index
without storing a list of the body results. The index tracks a bound
on both nesting and the size of a signed query. -/
namespace Grid.Physical
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}

inductive Plan (X : Finset (Point (Fin d))) (B : ℕ) : ℕ → Type
  | bit (b : Bool) : Plan X B 1
  | same {k : ℕ} (a b : Addr X) (h : a.length+b.length ≤ k) : Plan X B (k+1)
  | flip {i : ℕ} (p : Plan X B i) : Plan X B (i+1)
  | both {i j : ℕ} (p : Plan X B i) (q : Plan X B j) : Plan X B (max i j + 1)
  | all {m i : ℕ} (hm : m ≤ B) (p : Fin m → Plan X B i) : Plan X B (i+1)
  | lift {i j : ℕ} (h : i ≤ j) (p : Plan X B i) : Plan X B j

variable {i j k : ℕ}

def Plan.answer (D : Tape X l) : {k : ℕ} → Plan X B k → Bool
  | _, .bit b => b
  | _, .same a b _ => (testBits D a b).equal
  | _, .flip p => !p.answer D
  | _, .both p q => p.answer D && q.answer D
  | _, .all _ p => rangeAll _ (fun t => (p t).answer D)
  | _, .lift _ p => p.answer D

def Plan.nodes : {k : ℕ} → Plan X B k → ℕ
  | _, .bit _ | _, .same .. => 1
  | _, .flip p => 1 + p.nodes
  | _, .both p q => 1 + p.nodes + q.nodes
  | _, .all _ p => 1 + ∑ t, (p t).nodes
  | _, .lift _ p => p.nodes

theorem nodes_le (p : Plan X B k) : p.nodes ≤ (B+4)^k := by
  induction p with
  | bit => simp [Plan.nodes]
  | same _ _ _ => exact Nat.one_le_pow _ _ (by omega)
  | @flip i p ih =>
    rw [Plan.nodes,pow_succ]
    have hn := Nat.one_le_pow i (B+4) (by omega)
    apply le_trans _ (Nat.mul_le_mul_left _ (show 2 ≤ B+4 by omega))
    omega
  | both _ _ a b => exact branch_bound (by omega) a b
  | @all m i hm p ih =>
    have h := Finset.sum_le_card_nsmul (univ : Finset (Fin m)) (fun t => (p t).nodes)
      ((B+4)^i) (fun t _ => ih t)
    rw [card_univ,Fintype.card_fin,smul_eq_mul] at h
    have hn := Nat.one_le_pow i (B+4) (by omega)
    rw [Plan.nodes,pow_succ]
    have h1 := Nat.mul_le_mul_right ((B+4)^i) hm
    rw [mul_comm _ (B+4),Nat.add_mul]
    omega
  | lift h _ ih => exact ih.trans (Nat.pow_le_pow_right (by omega) h)

def Plan.moves (D : Tape X l) : {k : ℕ} → Plan X B k → ℕ
  | _, .bit _ => 0
  | _, .same a b _ => (testBits D a b).moves
  | _, .flip p => p.moves D
  | _, .both p q => p.moves D + q.moves D
  | _, .all _ p => ∑ t, (p t).moves D
  | _, .lift _ p => p.moves D

def tapeSize (D : Tape X l) := (ScanDigits.pointBits X.card (coords D)).length

theorem moves_le_nodes (D : Tape X l) (p : Plan X B k) (h : k ≤ j) :
    p.moves D ≤ p.nodes * (2*d*j*tapeSize D) := by
  induction p with
  | bit => exact Nat.zero_le _
  | same a b hab =>
    rw [Plan.nodes,one_mul]
    exact (ScanDigits.compare_moves X.card (coords D) a b).trans
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega)))
  | flip _ ih =>
    rw [Plan.moves,Plan.nodes]
    exact (ih (by omega)).trans (Nat.mul_le_mul_right _ (by omega))
  | both _ _ a b =>
    rw [Plan.moves,Plan.nodes,add_mul,add_mul]
    exact Nat.add_le_add ((a (by omega)).trans (Nat.le_add_left _ _)) (b (by omega))
  | all _ _ ih =>
    rw [Plan.moves,Plan.nodes,add_mul,Finset.sum_mul]
    apply le_trans _ (Nat.le_add_left _ _)
    exact sum_le_sum (fun t _ => ih t (by omega))
  | lift _ _ ih => exact ih (by omega)

def Plan.live : {k : ℕ} → Plan X B k → ℕ
  | _, .bit _ => 1
  | _, .same a b _ => a.length+b.length+1
  | _, .flip p => p.live+1
  | _, .both p q => max p.live q.live + 1
  | _, .all _ p => (univ.sup (fun t => (p t).live))+1
  | _, .lift _ p => p.live

theorem live_le (p : Plan X B k) : p.live ≤ k := by
  induction p with
  | bit => exact le_rfl
  | same _ _ h => exact Nat.succ_le_succ h
  | flip _ ih => exact Nat.succ_le_succ ih
  | both _ _ a b => exact Nat.succ_le_succ (max_le_max a b)
  | all _ _ ih => exact Nat.succ_le_succ (Finset.sup_le (fun t _ => ih t))
  | lift h _ ih => exact ih.trans h

theorem plan_cost (D : Tape X l) (p : Plan X B k) :
    p.live ≤ k ∧ p.nodes ≤ (B+4)^k ∧ p.moves D ≤ (B+4)^k * (2*d*k*tapeSize D) :=
  ⟨live_le p,nodes_le p,(moves_le_nodes D p le_rfl).trans (Nat.mul_le_mul_right _ (nodes_le p))⟩

end Grid.Physical
