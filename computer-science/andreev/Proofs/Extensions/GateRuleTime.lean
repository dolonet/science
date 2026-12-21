import MatrixGate
import GridEntry
import FieldInverse

namespace Andreev.Bit

open DG285.Grid Andreev.Network Andreev.Unroll Andreev.MatrixGate

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)} {u : ∀ i, F i}
  {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)}

private theorem bitValueTime (ops : FieldTime x f) (b : Bool) :
    ValueTime x f (fun i => (b.toNat : F i)) := by
  cases b
  · simpa using ops.zero
  · simpa using ops.one

theorem GridCircuitTime.gateTest (h : GridCircuitTime x c) (ops : FieldTime x f)
    (hu : ValueTime x f u) :
    TestTime x (fun i => (Numbering.fin (s i)).prod ((f i).prod (f i)))
      (fun i p => rule (c i) (u i) p.1 p.2.1 p.2.2) := by
  letI : Finite Record := Finite.of_injective _ DG285.Plane.recordEquiv.injective
  have nodes : SizeTime x (fun i => Numbering.fin (s i)) := circuitWord_gateCount_time h.word
  refine TestTime.build _ (nodes.prod (ops.size.prod ops.size)) ?_
  intro J B _ y r p env arg
  have circuit := (h.pull r env).word
  have fld := ops.pull r env
  have j := arg.fst (fld.size.prod fld.size)
  have pair := arg.snd (fld.size.prod fld.size)
  have d := pair.fst fld.size
  have v := pair.snd fld.size
  have output : ValueTime y (fun i => Numbering.fin (s (r i))) (fun i => (c (r i)).output) :=
    circuitWord_output_time circuit
  have isOutput := j.eq output
  have regular : WordTime y (fun i => [truthBit (∃ t : Record, Legal ((c (r i)).node (p i).1) t ∧
      (p i).2.1 = (t.result.toNat : F (r i)) ∧ (p i).2.2 = pack (u (r i)) t.left t.right ∧
      ((p i).1 = (c (r i)).output → t.result = true))]) := by
    apply WordTime.anyFixed
    intro t
    have checks := grid_legal_time (c := fun i => c (r i)) circuit j t
    have packed := fld.add (bitValueTime fld t.left)
      (fld.mul (hu.pull r env) (bitValueTime fld t.right))
    exact checks.truthAnd ((d.eq (bitValueTime fld t.result)).truthAnd
      ((v.eq packed).truthAnd (isOutput.truthImplies (WordTime.fixed y [truthBit (t.result = true)]))))
  have inputs : SizeTime y (fun i => Numbering.fin (n (r i))) := circuitWord_inputCount_time circuit
  have inputTest : TestTime y (fun i => Numbering.fin (n (r i)))
      (fun i a => (p i).1 = (c (r i)).input a) := by
    refine TestTime.build _ inputs ?_
    intro L C _ z g a subEnv aTime
    have address : ValueTime z (fun i => Numbering.fin (s (r (g i))))
        (fun i => (c (r (g i))).input (a i)) :=
      circuitWord_inputAddress_time (subEnv.trans (circuit.reindex g)) a aTime
    exact (j.pull g subEnv).eq address
  exact regular.truthOr ((inputTest.any inputs).truthAnd
    (isOutput.truthAnd ((d.eq fld.zero).truthAnd (v.eq fld.one))))

#print axioms Andreev.Bit.GridCircuitTime.gateTest

end Andreev.Bit
