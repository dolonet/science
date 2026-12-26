import Grid.DispatchBits

/-! Geometric plans share the same control machine as the outer
program. A leaf either supplies a Boolean, scans two signed addresses
or starts one comparison on a numeric state. -/
namespace Grid.Physical.Dispatch
open Finset Succinct SuccinctCost Scan
open ScanDigits (SignedRow signedSum)
variable {d B : ℕ} {n : Fin d → ℤ}
variable {X : Finset (Point (Fin d))} {l : List (Raw (Fin d) B)}
variable {D : Tape X l} {k i j : ℕ}
variable {E : Tape (screen n) l}
variable {b : Engine}
variable {F : Book D}
open Wire

inductive Op (X : Finset (Point (Fin d))) (l : List (Raw (Fin d) B)) where
  | bit (x : Bool)
  | equal (a c : Addr X)
  | check (r : State X l) (f : Family)

def operation (P : Port F) (b : Engine) : Action (Op X l)
  | .bit x => ReaderStep.bit x
  | .equal a c => ReaderStep.bit
      (((BookTape.compareBookInput (d:=d) P.bits a c).map ScanDigits.Comparison.equal).getD false)
  | .check r f => localBit P r f b

def lower (l : List (Raw (Fin d) B)) : {i : ℕ} → Plan X B i → Tree (Op X l) B
  | _, .bit v => .leaf (.bit v)
  | _, .same a c _ => .leaf (.equal a c)
  | _, .flip p => .flip (lower l p)
  | _, .both p q => .fork true (lower l p) (lower l q)
  | _, .all h p => .many .all h (fun j => lower l (p j))
  | _, .lift _ p => lower l p

theorem lower_cost (p : Plan X B i) :
    (lower l p).weight = p.nodes ∧ (lower l p).height ≤ p.live := by
  induction p with
  | bit _ => exact ⟨rfl,le_rfl⟩
  | same a c _ => exact ⟨rfl,Nat.succ_le_succ (Nat.zero_le _)⟩
  | flip _ ih =>
    rw [lower,Tree.weight,Tree.height,Plan.nodes,Plan.live,ih.1,add_comm]
    exact ⟨rfl,Nat.succ_le_succ ih.2⟩
  | both _ _ a c =>
    rw [lower,Tree.weight,Tree.height,Plan.nodes,Plan.live,a.1,c.1]
    exact ⟨rfl,Nat.succ_le_succ (max_le_max a.2 c.2)⟩
  | all _ _ ih =>
    rw [lower,Tree.weight,Tree.height,Plan.nodes,Plan.live]
    exact ⟨congrArg (1+·) (sum_congr rfl fun j _ => (ih j).1),
      Nat.succ_le_succ (Finset.sup_mono_fun (fun j _ => (ih j).2))⟩
  | lift _ _ ih => exact ih

theorem bool_loop {m : ℕ} (p : Fin m → Bool) (j : ℕ) (h : j ≤ m) :
    ReaderStep.loop (α:=Bool) .all (fun t => ReaderStep.bit (p t)) j h =
      ReaderStep.bit (below m p j h) := by
  induction j with
  | zero => rfl
  | succ j ih => rw [ReaderStep.loop,ih,below]; rfl

theorem lower_eval (P : Port F) (b : Engine) (p : Plan X B i) :
    (lower l p).eval (operation P b) = ReaderStep.bit (answer P p) := by
  induction p with
  | bit | same => rfl
  | flip _ ih => rw [lower,Tree.eval,ih]; rfl
  | both _ _ a c => rw [lower,Tree.eval,a,c]; rfl
  | all _ _ ih => simp only [lower,Tree.eval,ih,bool_loop]; rfl
  | lift _ _ ih => exact ih

end Grid.Physical.Dispatch
