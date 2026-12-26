import Grid.LPathBranch

/-! Countdown loop with the index in the second free word and
the partial conjunction or disjunction in the first. -/
namespace Grid.LPath
open Closed Closed.Register LBank
open Grid.Register (Expr Procedure)
open Grid.Register.RSpace
open BudgetRun
open Scan (Engine)
variable {r b : ℕ}
open Physical (ReaderStep combine)
variable {v u t : File r} {x y z tail : Stream} {e : Env b}

open Closed.Macro
open Scan (Fold)

def extended (e : Env b) : Env (b+2) :=
  ⟨e.size,e.packet,(fun i => Nat.casesOn i (b+1) e.slot),
    by have := e.hs; omega,by have := e.hp; omega,by
      intro i
      cases i with
      | zero => exact Nat.lt_succ_self _
      | succ i => exact (e.he i).trans_le (by omega)⟩

theorem Safe.extended (h : Safe e) : Safe (Grid.LPath.extended e) := by
  refine ⟨by have := h.room; omega,h.size,h.packet,fun i => ?_⟩
  cases i with
  | zero => change b+1 ≠ 1; have := h.room; omega
  | succ i => exact h.slot i

theorem holds_extended (s : Grid.Register.Store) (he : Holds e s v) {j : ℕ}
    (hj : v (reg (b+1)) = j) : Holds (extended e) (s.push j) v := by
  refine ⟨he.1,he.2.1,fun i => ?_⟩
  cases i with
  | zero => exact hj
  | succ i => exact he.2.2 i

def looking (i : Fin (r+10)) (src : Tape) (w : ℕ) (v : File r) :=
  selected i (bank src w v) (digits w (v i))

def hasMore (i : Fin (r+10)) : Closed.Test (r+10) := .not (.endmark (.work i))

theorem hasMore_eq (i : Fin (r+10)) (src : Tape) (w : ℕ) (v : File r) (hv : Fits v w) :
    (hasMore i).eval (looking i src w v) = decide (0 < v i) := by
  have E : (seekTape [] (digits w (v i))).endmark = true ↔ v i = 0 := by
    rw [seekOne_zero,digits_value _ _ (hv i)]
  simp only [hasMore,looking,selected,Closed.Test.eval,Head.get,Closed.Store.work_setHead_work]
  have he : (seekTape [] (digits w (v i))).endmark = decide (v i = 0) :=
    Bool.eq_iff_iff.mpr (by rw [E,decide_eq_true_eq])
  rw [he]
  by_cases hz : v i = 0
  · simp [hz]
  · simp [hz,Nat.pos_of_ne_zero hz]

def sweep (f : Fold) (b : ℕ) (c : Prog r) : Prog r :=
  let i := reg (b+1)
  .repeatWhile (hasMore i) (.seq (.deterministic (rewind (.work i)))
    (.seq (.deterministic (decrement i)) (.seq c
      (.seq (.deterministic (merge b (b+2) (ReaderStep.every f)))
        (.deterministic (seekOne i))))))

def part (p : Procedure .path) (s : Grid.Register.Store) (f : Fold) {n : ℕ} (j : ℕ) (hj : j ≤ n) :=
  ReaderStep.loop f (fun i : Fin n => p.eval (s.push i.val)) j hj

theorem unit (b a : Bool) : combine b a b = a := by cases b <;> cases a <;> rfl
theorem assoc (b a c d : Bool) :
    combine b (combine b a c) d = combine b a (combine b c d) := by
  cases b <;> cases a <;> cases c <;> cases d <;> rfl

end Grid.LPath
