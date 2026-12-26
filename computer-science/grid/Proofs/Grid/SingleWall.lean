import Grid.SingleStart
import Grid.SingleBlockInput

/-! The input itself is the bottom of track one. The new anchor
is immediately to the left of the first input cell. -/
namespace Grid.SingleTape
open Complexity.CookTableau
open GreedyRun.Control (FiniteCode)
variable {q a r : ℕ}

open FiniteLower ApproxRun GreedyRun
open GreedyRun.Stacks (Cell anchor vacant slot edit)
variable {k : ℕ}

abbrev Letter (k : ℕ) := Cell Symbol (k+2)
abbrev Bits := List Bool

def ink (a : Symbol) : Letter k := edit vacant 1 (some a)
def glyph (b : Bool) : Letter k := ink (Symbol.digit b)

def bare (xs : List Symbol) (z : ℤ) : Letter k :=
  if 0 ≤ z then ((xs.get? z.toNat).map ink).getD vacant else vacant

def wall (xs : List Symbol) : ℤ → Letter k := Control.assign (bare xs) (-1) anchor

theorem wall_at (xs : List Symbol) (j : ℕ) :
    wall (k:=k) xs j = ((xs.get? j).map ink).getD vacant := by
  simp [wall,Control.assign,bare,show (j:ℤ) ≠ -1 by omega]

theorem wall_end (xs : List Symbol) : wall (k:=k) xs xs.length = vacant := by
  rw [wall_at,List.get?_eq_none.mpr le_rfl]; rfl

theorem wall_front (xs : List Symbol) : wall (k:=k) xs (-1) = anchor := Control.assign_same ..

theorem wall_append (xs : List Symbol) (a : Symbol) :
    Control.assign (wall (k:=k) xs) xs.length (ink a) = wall (xs ++ [a]) := by
  funext z
  by_cases hz : 0 ≤ z
  · lift z to ℕ using hz
    by_cases h : z = xs.length
    · subst z
      rw [Control.assign_same,wall_at,List.get?_append_right le_rfl,Nat.sub_self]; rfl
    · rw [Control.assign,if_neg (by omega),wall_at,wall_at]
      by_cases hj : z < xs.length
      · rw [List.get?_append hj]
      · rw [List.get?_eq_none.mpr (by omega : xs.length ≤ z),
          List.get?_eq_none.mpr (by simp; omega : (xs ++ [a]).length ≤ z)]
  · simp [Control.assign,wall,bare,hz,show z ≠ ↑xs.length by omega]

def words (x w : Bits) := x.map Symbol.digit ++ [Symbol.openTree] ++ w.map Symbol.digit

theorem physical_word (x w : Bits) :
    Stacks.Packed (SingleBlock.initial k x w) (fun z => wall (words x w) (z-1)) := by
  refine ⟨wall_front _,fun j => ?_⟩
  simp only [add_sub_cancel_right,wall_at]
  constructor
  · cases (words x w).get? j <;> simp [anchor,vacant,ink,edit]
  intro i
  by_cases h : i = 1
  · subst i
    rw [SingleBlock.on_track_one,SingleBlock.stagedWord,List.reverse_reverse]
    change _ = (words x w).get? j
    cases (words x w).get? j with
    | none => rfl
    | some a => exact Stacks.slot_edit_same ..
  · rw [SingleBlock.on_other_track _ _ _ h]
    cases (words x w).get? j with
    | none => simp [Stacks.slot,vacant]
    | some a =>
      change Stacks.slot (edit vacant 1 (some a)) i = _
      rw [Stacks.slot_edit_other _ _ _ _ h]
      simp [Stacks.slot,vacant]

end Grid.SingleTape
