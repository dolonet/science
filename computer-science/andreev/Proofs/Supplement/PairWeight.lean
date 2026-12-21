import PairOverlap
import CellFactor

namespace Andreev.PairLists

open Andreev.Cuts MvPolynomial DG285

/-- A single cell is allowed one variable or one scalar, over any coefficient field. -/
theorem two_weights (R : Type) [Field R] {I : Type} {a b : I} (hne : a ≠ b)
    (u : Factor R I) : asPoly u ≠ X a + X b := by
  classical
  intro eq
  have test (f : I → R) := congrArg (eval f) eq
  cases u with
  | inl c =>
    have zero := test (fun _ => 0)
    have one := test (fun i => if i = a then 1 else 0)
    simp [asPoly] at zero
    simp [asPoly, zero, Ne.symm hne] at one
  | inr i =>
    by_cases h : i = a
    · have h1 := test (fun x => if x = b then 1 else 0)
      simp [asPoly, h, hne] at h1
    · have h1 := test (fun x => if x = a then 1 else 0)
      simp [asPoly, h, Ne.symm hne] at h1

open scoped Classical

/-- In the overlapping example the sum of the switch labels at zero
cannot be assigned to that cell by a projection. -/
theorem overlap_weight (R : Type) [Field R] (u : Factor R Bool) :
    asPoly u ≠ ∑ b : Bool, (if overlapMenu b 0 then X b else 0 : MvPolynomial Bool R) := by
  simp only [Fintype.sum_bool, if_pos (show overlapMenu true 0 from Or.inl rfl),
    if_pos (show overlapMenu false 0 from Or.inl rfl)]
  exact two_weights R (a := true) (b := false) (by decide) u

#print axioms two_weights
#print axioms overlap_weight

end Andreev.PairLists
