import Grid.SingleStored

/-! Each step after guessing is forced, including the failing
outcome. A rejecting run can never be repaired by waiting. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

variable {A : Type} (P : Block (k+2) Bool) (pick : A → Option Bool)

def point (s : Control.Config (Stage P) (Letter k)) (p : ℤ)
    (g : ℤ → Letter k) : Point P := ⟨.inr s.control,p,g⟩

theorem follows_steps {s t : Control.Config (Stage P) (Letter k)} {n}
    (hs : Control.Steps (Stacks.tapeMachine P.machine) n s t) (hb : Silent s.input)
    {p : ℤ} {g} (h : Control.Stored vacant g p s.work) :
    ∃ q f, Follows (program P pick) n (point P s p g) (point P t q f) := by
  induction hs generalizing p g with
  | nil => exact ⟨_,_,.nil _⟩
  | @cons n s t hp _ ih =>
    let cmd := (Stacks.tapeMachine P.machine).command s.control s.input.cell s.work.cell
    have hw := (h.write cmd.symbol).move cmd.workMove
    obtain ⟨q,f,hf⟩ := ih (hb.move cmd.inputMove) hw
    refine ⟨q,f,.cons (by intro h; cases h) ?_ hf⟩
    intro c
    simp only [program,System.next,point,command,normal,hp,Bool.false_eq_true,if_false,
      ← h.at_cell,← hb.cell,offset,Control.Machine.step]

def result (b : Bool) (p : ℤ) (g : ℤ → Letter k) : Point P :=
  ⟨.inr (Stacks.ready (.inr b)),p,g⟩

theorem success (p : ℤ) (g : ℤ → Letter k) (c : A) :
    (program P pick).accepts 1 (result P true p g) := by
  rw [System.accepts]
  exact ⟨c,rfl⟩

theorem failure (p : ℤ) (g : ℤ → Letter k) (t : ℕ) :
    ¬ (program P pick).accepts t (result P false p g) := by
  induction t with
  | zero => intro h; cases h
  | succ t ih =>
    rw [System.accepts]
    rintro ⟨c,hc⟩
    have he : (program P pick).next (result P false p g) c = result P false p g := by
      change Snapshot.mk _ (p+0) (Control.assign g p (g p)) = _
      rw [keep,add_zero]
      rfl
    rw [he] at hc
    exact ih hc

end Grid.SingleTape
