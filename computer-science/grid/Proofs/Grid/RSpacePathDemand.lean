import Grid.RSpacePacket

/-! A procedure's total witness demand does not depend on witness bits.
An absent packet bit never creates a new position, and discarding final
padding does not require saving its bits. -/
namespace Grid.Register.RSpace
open Physical
open Scan (Engine)

def loopDemand (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => f n+loopDemand f n

def demand : {e : Engine} → Procedure e → Store → ℕ
  | _,.base _,_ => 0
  | _,.flip p,s => demand p s
  | _,.fork _ p q,s => demand p s+demand q s
  | _,.branch c p q,s => if c.test s then demand p s else demand q s
  | _,.many _ n p,s => loopDemand (fun j => demand p (s.push j)) (n.eval s)
  | _,.path n padding ruler _ _ _ _,s => (CircuitRun.binarySize (ruler.eval s)+2)*(n.eval s+padding.eval s)
  | _,.image n _,s => n.eval s
  | _,.vector _ _ _ _,_ => 0

theorem scan_drop (s : Store) (p : Expr) (width cap n v : ℕ) (w : Bits) :
    (scan s p width cap n v w).2 = w.drop (width*n) := by
  induction n generalizing v w with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan,ih,List.drop_drop,Nat.mul_succ]

private theorem nested_drop {m : ℕ} (f : Scan.Fold) (p : Fin m → ReaderStep Bool) (d : ℕ → ℕ)
    (H : ∀ i w, (p i w).2 = w.drop (d i.val)) (n : ℕ) (hn : n ≤ m) (w : Bits) :
    (ReaderStep.loop f p n hn w).2 = w.drop (loopDemand d n) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [ReaderStep.loop,ReaderStep.join,ih (Nat.le_of_succ_le hn),H,loopDemand,List.drop_drop]
    rw [Nat.add_comm (loopDemand d n)]

theorem procedure_drop {e : Engine} (p : Procedure e) (s : Store) (w : Bits) :
    (p.eval s w).2 = w.drop (demand p s) := by
  induction p generalizing s w with
  | base => rfl
  | flip _ ih => exact ih _ _
  | fork _ p q ip iq => simp [Procedure.eval,ReaderStep.join,demand,ip,iq,List.drop_drop,Nat.add_comm]
  | branch c p q ip iq =>
    simp only [Procedure.eval,demand]
    split
    · exact ip _ _
    · exact iq _ _
  | many f n p ih => exact nested_drop f _ _ (fun j v => ih (s.push j.val) v) _ le_rfl w
  | path n padding ruler cap start body accept =>
    simp only [Procedure.eval,demand,scan_drop,List.drop_drop,Nat.mul_add]
    rw [Nat.add_comm ((CircuitRun.binarySize (ruler.eval s)+2)*padding.eval s)]
  | image => rfl
  | vector => rfl

end Grid.Register.RSpace
