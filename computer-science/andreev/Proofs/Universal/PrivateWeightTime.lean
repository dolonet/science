import FrameTime
import PointCases
import ArrayPackingTime
import PackWeights

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit}

/-- Tabulate the input and check translation weights. -/
theorem FrameTime.oldWeight (t : FrameTime x f num e) (l : LayoutTime x s d) :
    MatrixTime x (fun i => pointNumber (s i) (d i)) (fun _ => Numbering.bool) f
      (fun i j b => (e i).oldWeight j b) := by
  have cols : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  refine MatrixTime.build _ l.pointSize cols t.ops.size ?_
  intro J B _ y r a b env ha hb
  have layout := l.pull r env
  have frame := t.pull r env
  refine layout.pointCases ha
    (fun j q => marks ((f (r j)).rank ((e (r j)).oldWeight q (b j))).val)
    ?_ ?_ ?_
  · intro K g _ _
    exact frame.ops.zero.reindex g
  · intro K g _ _
    have self := WordTime.self (y ∘ g)
    have ops := frame.ops.pull g self
    have slots := ((layout.reindex g).depth.div (WordTime.fixed _ (marks 64))).add
      (WordTime.fixed _ (marks 1))
    have weight := ops.pow (frame.alpha.pull g self) ((WordTime.fixed _ (marks 16)).mul slots)
    refine (ValueTime.cond (hb.toSymbol.reindex g) ops.zero weight).congr (fun _ => rfl) ?_
    intro k
    simp only [BitFrame.oldWeight, packSlots]
  · intro K g _ _
    have self := WordTime.self (y ∘ g)
    have ops := frame.ops.pull g self
    exact ValueTime.cond (hb.toSymbol.reindex g) ops.one ops.zero

end Andreev.Bit

#print axioms Andreev.Bit.FrameTime.oldWeight
