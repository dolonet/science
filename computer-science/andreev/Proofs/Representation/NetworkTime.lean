import EvalTime
import AssignTime
import AllowedTime
import PinTime

namespace Andreev.Bit

open Andreev.Network.Native Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}
  {b : ∀ i, Fin (n i) → Bool}

theorem WordTime.compileNet (h : WordTime x (fun i => circuitWord (C i))) :
    NetTime x (fun i => wireNum (n i) (m i)) (fun i => gateNum (m i))
      (fun i => Numbering.fin (n i)) (fun i => Native.compile (C i)) := by
  have hn := circuitWord_inputCount_time h
  have hm := circuitWord_gateCount_time h
  exact ⟨wireSize hn hm, gateSize hm, SizeTime.fin hn, h.compileLeft, h.compileRight,
    h.compileDest, h.compileAllowed, h.compileInput⟩

theorem WordTime.compileAssignment (h : WordTime x (fun i => circuitWord (C i)))
    (hb : WordTime x (fun i => List.ofFn (b i))) :
    MapTime x (fun i => wireNum (n i) (m i)) (fun _ => Numbering.bool)
      (fun i => assignment (C i) (b i)) := by
  have t := TestTime.ofBools (e := fun i => Numbering.fin (n i)) (a := b) hb
  have inputs := t.toMap (SizeTime.fin (circuitWord_inputCount_time h))
  exact h.assignmentFromEval inputs (h.circuitEval inputs)

theorem WordTime.compileAccepted (h : WordTime x (fun i => circuitWord (C i)))
    {a : ∀ i, {w // (C i).accepted w}} (ha : WordTime x (fun i => List.ofFn (a i).val)) :
    MapTime x (fun i => wireNum (n i) (m i)) (fun _ => Numbering.bool)
      (fun i => ((evaluationEquiv (C i)).symm (a i)).val) :=
  h.compileAssignment (b := fun i => (a i).val) ha

#print axioms WordTime.compileNet
#print axioms WordTime.compileAssignment
#print axioms WordTime.compileAccepted

end Andreev.Bit
