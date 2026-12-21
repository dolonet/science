import CompactNumber
import FrameTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

theorem LayoutTime.tapSize (l : LayoutTime x s d) :
    SizeTime x (fun i => Compact.tapNumber (s i) (d i)) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have half : SizeTime x (fun _ => Numbering.fin 2) := WordTime.fixed x _
  have five : SizeTime x (fun _ => Numbering.fin 5) := WordTime.fixed x _
  have six : SizeTime x (fun _ => Numbering.fin 6) := WordTime.fixed x _
  have words := SizeTime.fin l.blocks
  have inner := (SizeTime.fin l.depth).prod words
  have gates : SizeTime x (fun i => Numbering.fin (s i + 1)) :=
    SizeTime.fin (l.bound.add (WordTime.fixed x (marks 1)))
  exact (inner.prod six).sum
    ((inner.prod (two.prod (half.prod two))).sum
      ((words.prod five).sum ((gates.prod (two.prod two)).sum ((SizeTime.fin l.bound).prod two))))

theorem LayoutTime.wireSize (l : LayoutTime x s d) :
    SizeTime x (fun i => Compact.wireNumber (d i)) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x _
  have one : SizeTime x (fun _ => Numbering.fin 1) := WordTime.fixed x _
  have six : SizeTime x (fun _ => Numbering.fin 6) := WordTime.fixed x _
  have slots : SizeTime x (fun i => Numbering.fin (packSlots (d i))) :=
    SizeTime.fin ((l.depth.div (WordTime.fixed x (marks 64))).add (WordTime.fixed x (marks 1)))
  exact (two.prod (l.placeSize.prod two)).sum (one.sum ((slots.prod six).sum (two.prod two)))

end Andreev.Bit

#print axioms Andreev.Bit.LayoutTime.tapSize
#print axioms Andreev.Bit.LayoutTime.wireSize
