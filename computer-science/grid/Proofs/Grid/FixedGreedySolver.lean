import Grid.FixedGreedyOutput

/-! A single finite program for both rectangular optimization problems,
given a finite implementation of the common file reader. -/
namespace Grid.FixedGreedy
open BudgetVerify FixedCheck FiniteProgram FiniteProgram.Realized

def solve (full : Bool) (x : Bits) : Option Bits :=
  match reader false x with
  | none => none
  | some a => if 1 ≤ a.1.length then some (print (a.1,a.2.1,a.2.2,[]) full) else none

theorem solve_code (full : Bool) (hr : Realized (reader false)) : Realized (solve full) := by
  let f (z : Bits × RawBox) : Option Bits :=
    if decide (1 ≤ z.2.1.length) then
      some (print (z.2.1,z.2.2.1,z.2.2.2,[]) full) else none
  have hf : Realized f := ((const 1).le snd.left.len).branch
    ((print_code full).comp (snd.left.pair (snd.right.left.pair
      (snd.right.right.pair (const []))))).wrap (const none)
  apply (hr.casesOpt (const none) hf).congr
  intro x; unfold solve
  cases reader false x with
  | none => rfl
  | some a => simp [f]

theorem solve_result (full : Bool) (x : Bits) :
    (solve full x = none ↔ ¬∃ b, readRect x = some b ∧ 0 < b.sides.length) ∧
    ∀ b, readRect x = some b → 0 < b.sides.length →
      ∃ out, solve full x = some out ∧ GreedyRun.PrintedApprox b full out := by
  unfold solve reader input
  simp only [Bool.false_eq_true,if_false]
  cases readRect x with
  | none => simp
  | some b =>
    by_cases h : 0 < b.sides.length
    · simp [data,show 1 ≤ b.sides.length from h]
      exact ⟨List.ne_nil_of_length_pos h,fun _ => print_correct b full⟩
    · have he : b.sides = [] := List.length_eq_zero.mp (by omega)
      simp [data,he]

def Optimizes (full : Bool) : Prop :=
  ∃ p : Code Bits (Option Bits), p.safe ∧ ∃ K d : ℕ, ∀ x : Bits,
    (p.exec x).2 ≤ K*(x.length+1)^d ∧
    ((p.exec x).1 = none ↔ ¬∃ b, readRect x = some b ∧ 0 < b.sides.length) ∧
    ∀ b, readRect x = some b → 0 < b.sides.length →
      ∃ out, (p.exec x).1 = some out ∧ GreedyRun.PrintedApprox b full out

theorem optimizes (full : Bool) (hr : Realized (reader false)) : Optimizes full := by
  obtain ⟨p,hp,K,d,h⟩ := (solve_code full hr).polynomial
  refine ⟨p,hp,K*2^d,d,fun x => ⟨?_,?_⟩⟩
  · have hh : width x+1 ≤ 2*(x.length+1) := by rw [bits_width]; omega
    rw [Nat.mul_assoc,← Nat.mul_pow]
    exact ((Nat.le_add_left _ _).trans (h x).2).trans
      (Nat.mul_le_mul_left K (Nat.pow_le_pow_left hh d))
  · rw [(h x).1]; exact solve_result full x

end Grid.FixedGreedy
