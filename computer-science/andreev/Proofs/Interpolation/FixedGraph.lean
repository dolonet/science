import FixedHigh
import FixedLow

namespace Andreev.Bit.WideInput

open DG285.Membership.FieldInput

/-- Decide which construction to run from the final degree and the field order. -/
theorem fixed_graph {I : Type*} (s : I → WideInput)
    (can : ∀ i, (s i).Canonical)
    (hh : ∀ i, 2 ≤ (s i).a.f.natDegree)
    (bound : ∀ i, (48504000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
      fixedMargin (s i).a.p (s i).a.f.natDegree (s i).cap) :
    Built s := by
  let x := fun i => (s i).word
  have source := WordTime.self x
  have order : WordTime x (fun i => marks (Q (s i).a.f)) :=
    source.left.right.right.right.left
  have cap : WordTime x (fun i => marks (s i).cap) := source.right
  let p := fun i => (s i).cap ≤ Q (s i).a.f / 3
  have test : WordTime x (fun i => [truthBit (p i)]) :=
    WordTime.ofDecide (cap.le (order.div (WordTime.fixed x (marks 3))))
  unfold Built
  refine GraphTableTime.cases test ?_ ?_
  · exact low_built (fun i : {i // p i} => s i.val) (fun i => can i.val)
      (fun i => i.property)
  · exact high_built (fun i : {i // ¬p i} => s i.val) (fun i => hh i.val)
      (fun i => bound i.val) (fun i => Nat.lt_of_not_ge i.property)

#print axioms fixed_graph

end Andreev.Bit.WideInput
