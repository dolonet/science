import Grid.StaticRunStep
import Grid.StaticCommand

/-! Running the finite scripts. Both controllers stop at the first
return. The leaf handler handles direct operations only. Calls use
the environment and the statically selected subroutine. -/
namespace Grid.Physical.Static
open Scan Direct
open ScanDigits (SignedRow)
variable {a b c e g h m t B d : ℕ}

open Run
open Dispatch (Machine Action steps output)
variable (A : Input B d m t)

variable (v : Fin m → Bool) (f : Action (Direct.Op m t)) (o : Oracle m t)
  (z : Focus m t)

def untilReturn : ℕ → Machine B → Machine B
  | 0,s => s
  | i+1,s => if halted s.1 then s else untilReturn i (Run.step A v f o z s)

theorem early_eq (i : ℕ) (s : Machine B) :
    untilReturn A v f o z i s = Run.drive A v f o z i s := by
  induction i generalizing s with
  | zero => rfl
  | succ i ih =>
    rw [untilReturn,Run.drive]
    split
    · next h =>
      rcases s with ⟨r|⟨(_|⟨a,r⟩),x⟩,s⟩ <;> try contradiction
      have hh (k : ℕ) : Run.drive A v f o z k (.ret [] x,s) = (.ret [] x,s) := by
        induction k with
        | zero => rfl
        | succ _ h => exact h
      exact (hh i).symm
    exact ih _

def localRun (u : Sub a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (i : ℕ) :=
  let env := Env.ofSub (bind u j)
  let code := subroutine r l (tag j)
  untilReturn A (port j) (base A) (defaultOracle (base A)) (Focus.start env code)
    i (.enter [],[])

theorem localRun_eq (u : Sub a b m t) (r : State a b) (l : Family) (j : Direct.Job m) (i : ℕ) :
    localRun A u r l j i =
      Dispatch.drive (base A) (command A (u.st r) l j) i (.enter [],[]) := by
  unfold localRun
  rw [early_eq,fromSub_exact _ _ _ _ (defaultOracle_agrees _),local_eq]

def localAnswer (u : Sub a b m t) (r : State a b) (l : Family) (j : Direct.Job m) :=
  output (localRun A u r l j (steps A.bits.length 38)).1

theorem answer_eq (u : Sub a b m t) (r : State a b) (l : Family) :
    localAnswer A u r l = solve A (u.st r) l := by
  funext j
  rw [localAnswer,localRun_eq]; rfl

def invoke (k : Engine) : Oracle m t :=
  fun u r l => localCall (localAnswer A u r l) k

theorem invocation (k : Engine) : OracleAgrees (Direct.operation A k (solve A)) (invoke A k) := by
  intro a b u r l
  simp only [invoke,answer_eq,Direct.operation]

end Grid.Physical.Static
