import PaperPathsInput
import ExactTimed

namespace Andreev.Paper

open Andreev.Bit Andreev.Word Andreev.CubicFiber

/-- Replace a letter of order three by the two copies that give its
inverse. The first letter is kept unchanged. -/
def invertLetters (w : List Bool) : List Bool :=
  w.bind (fun b => if b then [true, true] else [false])

theorem invertLetters_length (w : List Bool) :
    w.length ≤ (invertLetters w).length ∧ (invertLetters w).length ≤ 2 * w.length := by
  induction w with
  | nil => exact ⟨le_rfl, le_rfl⟩
  | cons b w h =>
    cases b <;> simp only [invertLetters, List.cons_bind, if_false, if_true,
      Bool.false_eq_true, List.singleton_append, List.cons_append, List.nil_append,
      List.length_cons] at h ⊢ <;> omega

/-- False denotes A and true denotes D. In the underlying order-three
notation D is the square of the turn at c. -/
noncomputable def directStep {K : Type} [Field K] (c : K) (b : Bool) (x : Option K) :=
  if b then turn c (turn c x) else turn 1 x

/-- Direct words act from right to left in the projective line. -/
noncomputable def directWalk {K : Type} [Field K] (c : K) (w : List Bool) :=
  walk c (invertLetters w)

theorem directWalk_cons {K : Type} [Field K] (c : K) (b : Bool) (w : List Bool) (x : Option K) :
    directWalk c (b :: w) x = directStep c b (directWalk c w x) := by
  cases b <;> rfl

theorem directStep_A {K : Type} [Field K] (c x : K) (h : x ≠ 1) :
    directStep c false (some x) = some (1 / (1 - x)) := by
  simp [directStep, turn, h, tau]

theorem directStep_D {K : Type} [Field K] {c : K} (hc : c ≠ 0) {x : K} (hx : x ≠ 0) :
    directStep c true (some x) = some (c - c^2/x) := by
  by_cases he : x = c
  · subst x
    simp [directStep, turn, hc, pow_two]
  · have ne := tau_ne_a hc hx he
    simp only [directStep, if_true, turn, if_neg he, if_neg ne, Option.some.injEq]
    rw [tau_tau hc hx he]
    field_simp [hx]
    ring

theorem directStep_boundary {K : Type} [Field K] {c : K} (hc : c ≠ 0) :
    directStep c false none = some 0 ∧ directStep c false (some 1) = none ∧
    directStep c true none = some c ∧ directStep c true (some 0) = none := by
  simp [directStep, turn, hc, Ne.symm hc, tau, pow_two]

theorem directWalk_invertLetters {K : Type} [Field K] {c : K} (hc : c ≠ 0)
    (w : List Bool) : directWalk c (invertLetters w) = walk c w := by
  funext x
  induction w with
  | nil => rfl
  | cons b w ih =>
    cases b
    · change directWalk c (false :: invertLetters w) x = turn 1 (walk c w x)
      rw [directWalk_cons, ih]
      rfl
    · change directWalk c (true :: true :: invertLetters w) x = turn c (walk c w x)
      rw [directWalk_cons, directWalk_cons, ih]
      exact turn_three hc _

theorem invertLettersTime {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {w : I → List Bool} (h : WordTime x w) :
    WordTime x (fun j => invertLetters (w j)) :=
  h.trans (WordTime.bind w _)

theorem directWalkTime {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ j, Field (K j)] {e : ∀ j, Numbering (K j)}
    {c : ∀ j, K j} {w : I → List Bool} {v : ∀ j, Option (K j)}
    (field : FieldTime x e) (hc : ValueTime x e c) (hw : WordTime x w)
    (hv : ValueTime x (fun j => (e j).option) v) :
    ValueTime x (fun j => (e j).option) (fun j => directWalk (c j) (w j) (v j)) :=
  field.walkTime hc (invertLettersTime hw) hv

/-- The actual largest length among the q direct words. -/
noncomputable def maxWordLength {K : Type} [Fintype K] (w : K → List Bool) :=
  Finset.univ.sup (fun a => (w a).length)

theorem length_le_max {K : Type} [Fintype K] (w : K → List Bool) (a : K) :
    (w a).length ≤ maxWordLength w :=
  Finset.le_sup (f := fun a => (w a).length) (Finset.mem_univ _)

theorem maxWordLength_le {K : Type} [Fintype K] {w : K → List Bool} {L : ℕ}
    (h : ∀ a, (w a).length ≤ L) : maxWordLength w ≤ L :=
  Finset.sup_le (fun a _ => h a)

end Andreev.Paper

#print axioms Andreev.Paper.directStep_D
#print axioms Andreev.Paper.directWalk_invertLetters
#print axioms Andreev.Paper.directWalkTime
#print axioms Andreev.Paper.maxWordLength_le
