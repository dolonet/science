import FrameTime
import RawClock

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit}

def offsetNumber : Numbering ChildOffset :=
  (Numbering.fin 64).prod (Numbering.bool.prod Numbering.bool)

private theorem scaleBitTime {b : I → Bool} {a : ∀ i, F i}
    (ops : FieldTime x f) (bit : ValueTime x (fun _ => Numbering.bool) b)
    (value : ValueTime x f a) :
    ValueTime x f (fun i => scalarBit (b i) • a i) := by
  refine (ValueTime.cond bit.toSymbol value ops.zero).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun z => marks ((f i).rank z).val)
  cases h : b i <;>
    simp [h, show scalarBit false = 0 from rfl, show scalarBit true = 1 from rfl]

theorem FrameTime.offset (t : FrameTime x f num e) (l : LayoutTime x s d) :
    MapTime x (fun _ => offsetNumber) f (fun i => (e i).offset (d i)) := by
  refine MapTime.build _ (WordTime.fixed x (marks offsetNumber.size)) t.ops.size ?_
  intro J B _ y r u env arg
  have ops := t.ops.pull r env
  have alpha := t.alpha.pull r env
  have depth := env.trans (l.depth.reindex r)
  have boolSize : SizeTime y (fun _ => Numbering.bool) := WordTime.fixed y (marks 2)
  have pairSize := boolSize.prod boolSize
  change ValueTime y (fun _ => (Numbering.fin 64).prod
    (Numbering.bool.prod Numbering.bool)) u at arg
  have residue : WordTime y (fun j => marks (u j).1.val) := arg.fst pairSize
  have flags := arg.snd pairSize
  have modulus : WordTime y (fun _ => marks 64) := WordTime.fixed y (marks 64)
  have six : WordTime y (fun _ => marks 6) := WordTime.fixed y (marks 6)
  have next := (residue.add (WordTime.fixed y (marks 1))).mod modulus
  have low := ops.rawWord alpha six modulus residue
  have nextWord := ops.rawWord alpha six modulus next
  have power := ops.pow alpha depth
  have high := ops.pow alpha (depth.add (WordTime.fixed y (marks 8)))
  have head := ops.mul (ops.add ops.one alpha) high
  have shift := ops.mul power (ops.add nextWord (ops.mul alpha low))
  have outgoing := scaleBitTime ops (flags.fst boolSize) power
  have incoming := scaleBitTime ops (flags.snd boolSize) ops.one
  simpa only [BitFrame.offset, ← BitFrame.raw_eq] using
    ops.add (ops.add (ops.add head shift) outgoing) incoming

end Andreev.Bit

#print axioms Andreev.Bit.offsetNumber
#print axioms Andreev.Bit.FrameTime.offset
