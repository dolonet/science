import MatrixGate
import GridCompareTime

namespace Andreev.Bit

open DG285.Grid Andreev.Network Andreev.Unroll Andreev.MatrixGate

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)} {u : ∀ i, F i}
  {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)}

theorem GridCircuitTime.wires (h : GridCircuitTime x c) (ops : FieldTime x f)
    (hu : ValueTime x f u) :
    MatrixTime x (fun i => Numbering.fin (s i)) (fun i => Numbering.fin (s i)) f
      (fun i => mat (c i) (u i)) := by
  let hasLeft : GateTag → Prop
    | .inr (.inr _) => True
    | _ => False
  let hasRight : GateTag → Prop
    | .inr (.inr (.inr _)) => True
    | _ => False
  have count : SizeTime x (fun i => Numbering.fin (s i)) :=
    circuitWord_gateCount_time h.word
  refine MatrixTime.build _ count count ops.size ?_
  intro J B _ y g row col env hr hc
  have word := (h.pull g env).word
  have field := ops.pull g env
  have tags := circuitWord_tag_time word row hr
  have usesLeft : WordTime y (fun i => [truthBit (hasLeft (gateTag ((c (g i)).node (row i))))]) :=
    tags.trans (WordTime.map _ (fun t => truthBit (hasLeft t)))
  have usesRight : WordTime y (fun i => [truthBit (hasRight (gateTag ((c (g i)).node (row i))))]) :=
    tags.trans (WordTime.map _ (fun t => truthBit (hasRight t)))
  have atLeft := (hc.equal (circuitWord_leftAddress_time word row hr)).ofDecide
  have atRight := (hc.equal (circuitWord_rightAddress_time word row hr)).ofDecide
  have left := ValueTime.cond (usesLeft.truthAnd atLeft) field.one field.zero
  have right := ValueTime.cond (usesRight.truthAnd atRight) (hu.pull g env) field.zero
  refine (field.add left right).congr (fun _ => rfl) ?_
  intro i
  apply congrArg (fun z => marks ((f (g i)).rank z).val)
  cases e : (c (g i)).node (row i) <;>
    simp [mat, MatrixGate.wire, e, hasLeft, hasRight, gateTag, leftAddress, rightAddress, forgetColumn,
      truthBit_iff, Numbering.fin, Numbering.rank, Fin.ext_iff]

#print axioms Andreev.Bit.GridCircuitTime.wires

end Andreev.Bit
