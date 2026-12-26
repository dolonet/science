import Grid.SinglePrefix

/-! After the last guessed symbol the head returns to the anchor.
The ready snapshot is the starting state of the stack simulation. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

variable {A : Type} (P : Block (k+2) Bool) (pick : A → Option Bool)

def back (xs : List Symbol) (n : ℕ) : Point P :=
  ⟨.inl 4,(n:ℤ)-1,wall xs⟩

def ready (x w : Bits) : Point P :=
  ⟨.inr (Stacks.ready P.machine.start),-1,wall (words x w)⟩

theorem no_anchor (xs : List Symbol) (n : ℕ) :
    Stacks.isAnchor (wall (k:=k) xs n) = false := by
  rw [wall_at]; cases xs.get? n <;> rfl

theorem back_step (xs : List Symbol) (n : ℕ) :
    Follows (program P pick) 1 (back P xs (n+1)) (back P xs n) := by
  apply Follows.one (by intro h; cases h)
  intro c
  simp [program,System.next,back,command,no_anchor,keep,Motion.delta,sub_eq_add_neg]

theorem rewind (x w : Bits) (n : ℕ) :
    Follows (program P pick) (n+1) (back P (words x w) n) (ready P x w) := by
  induction n with
  | zero =>
    apply Follows.one (by intro h; cases h)
    intro c
    have hh : Stacks.isAnchor (wall (k:=k) (words x w) (-1)) = true := by rw [wall_front]; rfl
    simp [System.next,program,command,back,hh,ready,keep,Motion.delta]
  | succ n ih =>
    rw [show n+1+1 = 1+(n+1) by omega]
    exact (back_step P pick _ _).append ih

theorem stop (x w : Bits) (c : A) (h : pick c = none) :
    (program P pick).next (guess P x w) c = back P (words x w) (words x w).length := by
  simp only [program,System.next,guess,command,h,Motion.delta,back,keep]
  rfl

theorem more (x w : Bits) (c : A) (b : Bool) (h : pick c = some b) :
    (program P pick).next (guess P x w) c = guess P x (w ++ [b]) := by
  have he : words x (w ++ [b]) = words x w ++ [Symbol.digit b] := by
    simp [words,List.append_assoc]
  simp only [program,System.next,guess,command,h,Motion.delta,he,glyph,wall_append]
  simp

end Grid.SingleTape
