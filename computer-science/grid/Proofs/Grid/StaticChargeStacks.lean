import Grid.StaticChargeCounters

/-! Simultaneous clocked runs of the actual controllers. The control
bound also covers a return, where there is no instruction to locate. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

open Dispatch (steps depth pack pack_spec)

theorem outer_stack (P : File) (w : List Bool) (i : ℕ) :
    depth (prefixCost A P w i).value.1 ≤ height P.root := by
  rw [prefix_eq,early_eq,direct_drive _ _ P.engine _ (solve A)]
  exact drive_bound A _ _ _ (invocation A _) (first P.root) i w

theorem inner_stack (p : Script 0 0) (s : Stack B) (u : Env a b m t) (r : State a b)
    (l : Family) (j : Direct.Job m) (n : ℕ)
    (h : locate A (first p) s = some (Focus.start u (.consult r l))) :
    depth (job A u.asSub r l j n).value.1 ≤ width calls p := by
  rw [job_eq,localRun,early_eq]
  have he := reached A p s u r l j h
  have hh : height (second u r l j).script ≤ width calls p := by omega
  exact (drive_bound A _ _ _ (defaultOracle_agrees _) (second u r l j) n []).trans hh

def stackUse (P : File) (w : List Bool) (i : ℕ)
    (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n : ℕ) :=
  (pack (prefixCost A P w i).value.1).length +
    (pack (job A u.asSub r l j n).value.1).length

theorem stack_reservation (ht : TrueInput A) (P : File) (w : List Bool) (i : ℕ)
    (s : Stack B) (u : Env a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (n : ℕ)
    (h : locate A (first P.root) s = some (Focus.start u (.consult r l))) :
    stackUse A P w i u r l j n ≤ 3*(sizeCode P.root+2)*(A.bits.length+2).size := by
  simp only [stackUse,(pack_spec _).1]
  rw [← Nat.add_mul,mul_comm 3, Nat.mul_assoc]
  have ho := outer_stack A P w i
  have hi := inner_stack A P.root s u r l j n h
  exact Nat.mul_le_mul (by unfold sizeCode; omega) (bitsPerWord_log _ _ ht.1)

end Grid.Physical.Static.Charge
