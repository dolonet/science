import FrameTime
import RawClock

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit}

variable {a : ∀ i, PackSite (d i)}

private theorem FieldTime.stampControl (field : FieldTime x f) {z : ∀ i, F i}
    (value : ValueTime x f z) (b : Bool) :
    ValueTime x f (fun i => scalarBit b • z i) := by
  cases b
  · simpa only [show scalarBit false = 0 from rfl, zero_smul] using field.zero
  · simpa only [show scalarBit true = 1 from rfl, one_smul] using value

theorem FrameTime.stamp (t : FrameTime x f num e) (l : LayoutTime x s d)
    (v : ValueTime x (fun i => siteNumber (d i)) a) (b c : Bool) :
    ValueTime x f (fun i => (e i).stamp (a i) b c) := by
  have residueSize : SizeTime x (fun _ => Numbering.fin 64) :=
    WordTime.fixed x (marks 64)
  have column := t.ops.rawWord t.alpha l.depth l.blocks (v.fst residueSize)
  have residue := t.ops.rawWord t.alpha (WordTime.fixed x (marks 6))
    (WordTime.fixed x (marks 64)) (v.snd residueSize)
  have high := t.ops.pow t.alpha (l.depth.add (WordTime.fixed x (marks 8)))
  have shift := t.ops.pow t.alpha l.depth
  have input := t.ops.pow t.alpha (l.depth.add (WordTime.fixed x (marks 6)))
  have check := t.ops.pow t.alpha (l.depth.add (WordTime.fixed x (marks 7)))
  have position := t.ops.add (t.ops.add high column) (t.ops.mul shift residue)
  simpa only [BitFrame.stamp, BitFrame.raw_eq] using
    t.ops.add (t.ops.add position (t.ops.stampControl input b)) (t.ops.stampControl check c)

#print axioms Andreev.Bit.FrameTime.stamp

end Andreev.Bit
