import PanelLabelTime
import DirectIndex
import DirectTrace
import DirectBitTime
import MatrixTime
import PadRows

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, Algebra Bit (F i)] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {m s d r n : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}
  {T Z : ∀ i, Finset (K i)} {Y : I → Type} {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (PackPoint (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i) ⊕ Fin (s i)) (T i)}

theorem RowTime.directPlanes (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (rs : WordTime x (fun i => marks (r i))) (cut : ∀ i, r i + n i ≤ s i)
    (hm : ∀ i, 0 < m i) :
    MatrixTime x (fun i => Numbering.fin (r i)) k (fun _ => num)
      (fun i j y => lowReading (S i) (e i) (hm i) (.inl (leftSlot (cut i) j)) (Z i) y) := by
  refine MatrixTime.build _ rs ops.size (WordTime.fixed x (marks num.size)) ?_
  intro J B _ y g j v env hj hv
  have fld := ops.pull g env
  have frame := t.pull g env
  have slot := ((left_slot_time rs l.bound cut).pull g env).apply
    ((SizeTime.fin l.bound).pull g env) hj
  have site : ValueTime y (fun i => pointNumber (s (g i)) (d (g i)))
      (fun i => .inl (leftSlot (cut (g i)) (j i))) := slot.inl
  have address := ((rows.siteAddress ops.size).pull g env).apply fld.size site
  have scale := ((ops.rootValues zeros).pull g env).apply fld.size address
  have readings := (rows.pull g env).sampleSite fld.size frame.ops.size site (fld.div hv scale)
  refine (frame.lowBit (fun i => hm (g i)) (readings.fst frame.ops.size)).congr (fun _ => rfl) ?_
  intro i
  exact congrArg (fun b => marks (num.rank b).val)
    (lowReading_apply (S (g i)) (e (g i)) (hm (g i)) _ (Z (g i)) (v i)).symm

end Andreev.Bit

#print axioms Andreev.Bit.RowTime.directPlanes
