import Grid.RegisterProcedure
import Grid.RFiniteExpr

/-! Procedure evaluation only consumes witness bits. This is a uniform
width invariant for the finite loop state, including malformed short
witnesses. -/
namespace Grid.Register.RFinite
open FiniteProgram Physical
open Scan (Engine Fold)
open FiniteProgram.Realized

theorem scan_tail (s : Store) (p : Expr) (width cap n v : ℕ) (w : Bits) :
    (scan s p width cap n v w).2.length ≤ w.length := by
  induction n generalizing v w with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih _ (w.drop width)).trans (by simp)

theorem reader_loop_tail {m : ℕ} (f : Fold) (p : Fin m → Step)
    (H : ∀ i w, (p i w).2.length ≤ w.length) (n : ℕ) (hn : n ≤ m) (w : Bits) :
    (ReaderStep.loop f p n hn w).2.length ≤ w.length := by
  induction n generalizing w with
  | zero => exact le_rfl
  | succ n ih =>
    exact (ih (Nat.le_of_succ_le hn) (p ⟨n,hn⟩ w).2).trans (H _ _)

theorem suffix {e : Engine} (p : Procedure e) (s : Store) (w : Bits) :
    (p.eval s w).2.length ≤ w.length := by
  induction p generalizing s w with
  | base => exact le_rfl
  | flip _ ih => exact ih _ _
  | fork _ p q ip iq => exact (iq s (p.eval s w).2).trans (ip s w)
  | branch c p q ip iq =>
    rw [Procedure.eval]
    split
    · exact ip _ _
    · exact iq _ _
  | many f n p ih =>
    exact reader_loop_tail f _ (fun i z => ih (s.push i.val) z) _ le_rfl w
  | path n padding ruler cap start body _ =>
    let k := CircuitRun.binarySize (ruler.eval s)+2
    let z := scan s body k (cap.eval s) (n.eval s) (start.eval s) w
    change (z.2.drop (k*padding.eval s)).length ≤ w.length
    rw [List.length_drop]
    exact (Nat.sub_le ..).trans (scan_tail s body k (cap.eval s) (n.eval s) (start.eval s) w)
  | image => simp [Procedure.eval]
  | vector => exact le_rfl

theorem combine_code {α : Type} [Data α] {p q : α → Bool} (flag : Bool)
    (hp : Realized p) (hq : Realized q) : Realized (fun x => Physical.combine flag (p x) (q x)) := by
  cases flag
  · exact hp.or hq
  · exact hp.and hq

theorem test_code {α : Type} [Data α] (p : Expr) (C : Context α) (H : ContextBound C) :
    Realized (fun x => p.test (C x)) := (scalar_code p C H).eqNum (const 1)

end Grid.Register.RFinite
