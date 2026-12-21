import FrameTime
import ChildOffsetTime
import PackWeights

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit}

private theorem childOffsetValue (l : LayoutTime x s d) {a : ∀ i, PackSite (d i)}
    (arg : ValueTime x (fun i => siteNumber (d i)) a) (b : Bool) :
    ValueTime x (fun _ => offsetNumber) (fun i => childOffset (a i) b) := by
  have residueSize : SizeTime x (fun _ => Numbering.fin 64) :=
    WordTime.fixed x (marks 64)
  have boolSize : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have bit (b : Bool) : ValueTime x (fun _ => Numbering.bool) (fun _ => b) :=
    WordTime.fixed x _
  have word : WordTime x (fun i => marks (a i).1.val) := arg.fst residueSize
  have residue := arg.snd residueSize
  have two := WordTime.fixed x (marks 2)
  have input := WordTime.fixed x (marks b.toNat)
  have carry := l.blocks.le ((two.mul word).add input)
  have outgoing := ValueTime.cond carry (bit true) (bit false)
  have flags := outgoing.pair (bit b) boolSize
  refine (residue.pair flags (boolSize.prod boolSize)).congr (fun _ => rfl) ?_
  intro i
  by_cases h : 2 ^ d i ≤ 2 * (a i).1.val + b.toNat <;> simp [childOffset, h, offsetNumber]

theorem FrameTime.childWeight (t : FrameTime x f num e) (l : LayoutTime x s d) :
    MatrixTime x (fun i => siteNumber (d i)) (fun _ => offsetNumber) f
      (fun i a c => (e i).childWeight a c) := by
  have cols : SizeTime x (fun _ => offsetNumber) :=
    WordTime.fixed x (marks offsetNumber.size)
  refine MatrixTime.build _ l.siteSize cols t.ops.size ?_
  intro J B _ y r a c env ha hc
  have layout := l.pull r env
  have ops := t.ops.pull r env
  have slots := (layout.depth.div (WordTime.fixed y (marks 64))).add
    (WordTime.fixed y (marks 1))
  have weight := ops.pow (t.alpha.pull r env) ((WordTime.fixed y (marks 8)).mul slots)
  have left := ValueTime.cond (hc.eq (childOffsetValue layout ha false)) ops.one ops.zero
  have right := ValueTime.cond (hc.eq (childOffsetValue layout ha true)) weight ops.zero
  refine (ops.add left right).congr (fun _ => rfl) ?_
  intro j
  simp only [BitFrame.childWeight, packSlots, truthBit_iff]

end Andreev.Bit

#print axioms Andreev.Bit.FrameTime.childWeight
