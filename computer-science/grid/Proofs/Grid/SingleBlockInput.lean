import Grid.FiniteLower

/-! The staged verifier starts after its caller has copied the physical
input into one stack. The sole separator distinguishes the instance
from the witness. The stack stores that stream in reverse order. -/
namespace Grid.SingleBlock
open FiniteLower ApproxRun

abbrev Bits := List Bool

def stagedWord (x w : Bits) : List Symbol :=
  (x.map Symbol.digit ++ [Symbol.openTree] ++ w.map Symbol.digit).reverse

def initial (k : ℕ) (x w : Bits) : Memory (k+2) :=
  Memory.write (fun _ => []) 1 (stagedWord x w)

def before (k : ℕ) (x w : Bits) : Ports (k+2) :=
  ⟨Head.readInput [],initial k x w,[]⟩

@[simp] theorem word_length (x w : Bits) : (stagedWord x w).length = x.length+w.length+1 := by
  simp only [stagedWord,List.length_reverse,List.length_append,List.length_map,List.length_singleton]
  omega

@[simp] theorem on_track_one (k : ℕ) (x w : Bits) : initial k x w 1 = stagedWord x w :=
  Memory.write_same ..

theorem on_other_track (k : ℕ) (x w : Bits) {j : Fin (k+2)} (h : j ≠ 1) :
    initial k x w j = [] :=
  Memory.write_other (fun _ => []) h _

theorem initial_bounded (k : ℕ) (x w : Bits) :
    GreedyRun.Stacks.Bounded (Block.state () (before k x w)) (x.length+w.length+1) := by
  intro j
  change (initial k x w j).length ≤ _
  by_cases h : j = 1
  · subst j; simp
  · rw [on_other_track k x w h,List.length_nil]
    exact Nat.zero_le _

end Grid.SingleBlock
