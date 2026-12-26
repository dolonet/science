import Grid.SingleGuess
import Grid.SingleBlockTape

/-! Initial work tape. The extra external input of the stack machine
is blank forever, so it requires no physical track. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

variable {A : Type} (P : Block (k+2) Bool) (pick : A → Option Bool)

def loaded (xs : List Symbol) : Control.Tape (Letter k) :=
  ⟨[],anchor,xs.map ink⟩

theorem stored_loaded (xs : List Symbol) :
    Control.Stored vacant (wall xs) (-1) (loaded (k:=k) xs) := by
  intro r
  cases r with
  | ofNat r =>
    cases r with
    | zero => simpa only [Int.ofNat_zero,add_zero] using (wall_front (k:=k) xs).symm
    | succ r =>
      rw [show -1+Int.ofNat (r+1) = (r:ℤ) by rw [Int.ofNat_eq_coe]; omega,wall_at]
      simp only [Control.Tape.observe,loaded,List.get?_map]
  | negSucc r =>
    have : -1 + Int.negSucc r < -1 := by have := Int.negSucc_lt_zero r; omega
    simp [loaded,Control.Tape.observe,wall,Control.assign,bare,ne_of_lt this,
      show ¬0 ≤ -1 + Int.negSucc r by omega]

theorem loaded_ok (x w : Bits) :
    Stacks.physical (Block.state (.inl P.entry : P.Label ⊕ Bool) (SingleBlock.before k x w))
      (loaded (words x w)) := by
  refine ⟨_,physical_word x w,fun i => ?_⟩
  rw [stored_loaded]
  congr 1
  omega

def Silent (h : Head) :=
  ∃ p, Control.Stored Mark.blank (fun _ => .blank) p (Control.Tape.ofHead h)

theorem silent_empty : Silent (Head.readInput []) :=
  ⟨0,Control.Stored.empty _⟩

theorem Silent.cell {h : Head} (s : Silent h) : h.cell = .blank := by
  obtain ⟨_,h⟩ := s
  exact h.at_cell

theorem Silent.move {h : Head} (s : Silent h) (m : Move) : Silent (h.move m) := by
  obtain ⟨p,hp⟩ := s
  refine ⟨p+Virtual.offset m,?_⟩
  cases m <;> exact hp.move _

end Grid.SingleTape
