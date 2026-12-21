import OddClock

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}

theorem Clock.shiftValue (h : Clock x f g) {a : ∀ i, PackSite (d i)}
    (arg : ValueTime x (fun i => siteNumber (d i)) a) (b : Bool) :
    ValueTime x (fun _ => offsets) (fun i => shiftIndex (g i).H (a i) b) := by
  have residueSize : SizeTime x (fun _ => Numbering.fin 64) :=
    WordTime.fixed x (marks 64)
  have digitSize : SizeTime x (fun _ => Numbering.fin 2) := WordTime.fixed x (marks 2)
  have boolSize : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have word : WordTime x (fun i => marks (a i).1.val) := arg.fst residueSize
  have two := WordTime.fixed x (marks 2)
  have input := WordTime.fixed x (marks b.toNat)
  have top : ValueTime x (fun _ => Numbering.fin 2)
      (fun i => (shiftIndex (g i).H (a i) b).2.1) :=
    (((two.mul word).add input).div h.layout.blocks).mod two
  have carry : ValueTime x (fun _ => Numbering.fin 2)
      (fun i => (shiftIndex (g i).H (a i) b).2.2.2) :=
    (((two.mul (word.mod h.width)).add input).div h.width).mod two
  have bit : ValueTime x (fun _ => Numbering.bool) (fun _ => b) := WordTime.fixed x _
  have low := bit.pair carry digitSize
  have flags := top.pair low (boolSize.prod digitSize)
  exact (arg.snd residueSize).pair flags (digitSize.prod (boolSize.prod digitSize))

theorem Clock.children (h : Clock x f g) :
    MatrixTime x (fun i => siteNumber (d i)) (fun _ => offsets) f
      (fun i => childWeight (F := F i) (d := d i) (g i).H) := by
  refine MatrixTime.build _ h.layout.siteSize (offsets_size x) h.ops.size ?_
  intro J B _ y r a c env ha hc
  have clock := h.pull r env
  have ops := clock.ops
  have slots := (clock.layout.depth.div (WordTime.fixed y (marks 64))).add
    (WordTime.fixed y (marks 1))
  have two := ops.add ops.one ops.one
  have weight := ops.pow two ((WordTime.fixed y (marks 8)).mul slots)
  have left := ValueTime.cond (hc.eq (clock.shiftValue ha false)) ops.one ops.zero
  have right := ValueTime.cond (hc.eq (clock.shiftValue ha true)) weight ops.zero
  simpa only [childWeight, packSlots, truthBit_iff, one_add_one_eq_two] using ops.add left right

end Andreev.OddPack

#print axioms Andreev.OddPack.Clock.shiftValue
#print axioms Andreev.OddPack.Clock.children
