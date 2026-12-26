import Grid.StaticChargeLoop
import Grid.DirectCallCost

/-! Running an inner job with the supplied assignment buffer.
The returned meter is for the executed prefix, up to and including
the terminal comparison or vector movement. -/
namespace Grid.Physical.Static.Charge
open Scan Direct Run
open Dispatch (Mark Stack Meter Machine)
variable {a b c e g h m t B d : ℕ}
variable (A : Input B d m t)

def buffer : Direct.Job m → List Bool
  | .propagate _ w _ | .final _ w => w.val
  | .image s => s
  | _ => []

theorem buffer_eq (j : Direct.Job m) : get (buffer j) = port j := by
  funext i
  have he (z : Direct.Vector m) : get z.val i = Direct.cell z i := by
    have hh := i.isLt.trans_eq z.property.symm
    rw [get,List.get?_eq_get hh]
    rfl
  have hn : get [] i = false := by simp [get]
  cases j <;> first | exact hn | exact he _ | rfl

def silent : Caller m t := fun _ _ _ w => ⟨(false,w),0⟩


variable (u : Sub a b m t) (r : State a b) (l : Family) (j : Direct.Job m)

def job (i : ℕ) :=
  count A (buffer j) silent (Focus.start (Env.ofSub (bind u j)) (subroutine r l (tag j)))
    i (.enter [],[]) 0

theorem job_eq (i : ℕ) : (job A u r l j i).value = localRun A u r l j i := by
  rw [job,count_eq,buffer_eq]
  rfl

theorem job_cost (ht : TrueInput A) {k : ℕ} (h : calls r l ≤ k) (i : ℕ) :
    (job A u r l j i).reads ≤ i*stepLimit A.bits.length k 0 := by
  let z := Focus.start (Env.ofSub (bind u j)) (subroutine r l (tag j))
  have hd := (call_bound r l (tag j)).trans h
  unfold demand at hd
  have hh : height z.script ≤ k := by exact ((Nat.le_add_left _ _).trans (Nat.le_add_right ..)).trans hd
  have hw : width noneDue z.script ≤ k := (Nat.le_add_left _ _).trans hd
  have hs : CallsFit (silent (m:=m) (t:=t)) noneDue k 0 := by
    intro _ _ _ _ _ _ _
    exact le_rfl
  have hg (n : ℕ) : Dispatch.depth
      (Run.drive A (get (buffer j)) (base A) (action silent) z n (.enter [],[])).1 ≤ k :=
    (drive_bound A _ _ _ (defaultOracle_agrees _) z n []).trans hh
  exact (count_bound A (buffer j) silent z ht i _ 0 noneDue hw hs hg).trans_eq (Nat.zero_add _)

end Grid.Physical.Static.Charge
