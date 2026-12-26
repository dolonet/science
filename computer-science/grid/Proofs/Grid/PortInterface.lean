import Grid.PortStructured
import Grid.PortWrite
import Grid.FiniteLowerInterface

/-! A raw bit-string entry and a serialized entry for multiple inputs.
The external file length controls the width of the program argument. -/
namespace Grid.FiniteLower.Port
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k : ℕ}

open FiniteProgram
variable {α β : Type} [a : Data α] [b : Data β]

structure Source (α : Type) [a : Data α] where
  input : α → List Bool
  width_le : ∀ x, width x ≤ 2*(input x).length
  read : ∀ k, Block (k+2) Unit
  runs : ∀ k x, ∃ n ≤ 6*(input x).length+6, ∃ h : Head, (read k).Run n
    ⟨Head.readInput (input x),blank (k+2),[]⟩ () ⟨h,startStack k a x,[]⟩

def raw : Source (List Bool) where
  input := id
  width_le := fun x => (bits_width x).le
  read := fun _ => capture 0
  runs := by
    intro k x
    obtain ⟨h,hh⟩ := capture_run (k:=k+2) 0 x
    exact ⟨_,by simp only [id_eq]; omega,h,hh⟩

def series (α : Type) [d : Data α] : Source α where
  input := fun x => encodeBits (encode d x)
  width_le := by
    intro x; rw [encodeBits_length]; have := lower_length d x; omega
  read := fun _ => captureTree 0
  runs := by
    intro k x
    obtain ⟨h,hh⟩ := capture_tree (k:=k+2) 0 (encode d x)
    exact ⟨_,by rw [encodeBits_length]; omega,h,hh⟩

theorem final_bound {L : Type} {M : GreedyRun.Stacks.Machine L Symbol k} {n : ℕ}
    {s t : State L Symbol k} (h : Trace M n s t) {m : ℕ}
    (hb : GreedyRun.Stacks.Bounded s m) : GreedyRun.Stacks.Bounded t (m+n) := by
  induction h generalizing m with
  | nil => exact hb
  | cons _ _ ih =>
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using
      ih (GreedyRun.Stacks.bounded_step M hb)

end Grid.FiniteLower.Port
