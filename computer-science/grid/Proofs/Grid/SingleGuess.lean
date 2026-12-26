import Grid.SingleRewind

/-! Any accepting branch finishes guessing. In the converse direction
we can guess any prescribed finite string, at one step per bit. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

variable {A : Type} (P : Block (k+2) Bool) (pick : A → Option Bool)

def nondet := program P (@id (Option Bool))
def det := program P (fun _ : Unit => none)

theorem write_bits (x w v : Bits) (t : ℕ)
    (h : (nondet P).accepts t (guess P x (w++v))) :
    (nondet P).accepts (v.length+t) (guess P x w) := by
  induction v generalizing w with
  | nil => simpa using h
  | cons b v ih =>
    rw [List.length_cons,Nat.succ_add,System.accepts]
    refine ⟨some b,?_⟩
    unfold nondet
    rw [more P id x w (some b) b rfl]
    apply ih
    simpa using h

theorem finish_guess (x w : Bits) (t : ℕ) (h : (nondet P).accepts t (guess P x w)) :
    ∃ v r, (nondet P).accepts r (ready P x v) := by
  induction t generalizing w with
  | zero => cases h
  | succ t ih =>
    rw [System.accepts] at h
    obtain ⟨c,hc⟩ := h
    unfold nondet at hc
    cases c with
    | none =>
      rw [stop P _ _ _ _ rfl] at hc
      obtain ⟨r,_,hr⟩ := (rewind P _ x w _).invert hc
      exact ⟨w,r,hr⟩
    | some b =>
      rw [more P id x w (some b) b rfl] at hc
      exact ih _ hc

theorem det_start (x : Bits) :
    Follows (det P) (2+x.length+1+(1+((words x []).length+1)))
      ((det P).startOn glyph x) (ready P x []) := by
  apply (prefix_run P _ x).append
  refine Follows.append ?_ (rewind P _ _ _ _)
  exact .one (by intro h; cases h) (fun _ => stop P _ x [] _ rfl)

theorem nd_start (x w : Bits) (t : ℕ) (h : (nondet P).accepts t (ready P x w)) :
    (nondet P).accepts (2+x.length+1+(w.length+(1+((words x w).length+1+t))))
      ((nondet P).startOn glyph x) := by
  apply (prefix_run P _ x).run none
  apply write_bits P x [] w
  rw [List.nil_append,add_comm 1,System.accepts]
  refine ⟨none,?_⟩
  unfold nondet
  rw [stop P _ _ _ _ rfl]
  exact (rewind P _ _ _ _).run none h

end Grid.SingleTape
