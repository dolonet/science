import GateSolution
import GridRowTime
import CubeTime

namespace Andreev.Bit

open DG285.Grid Andreev.Network Andreev.Unroll Andreev.MatrixGate

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)} {u : ∀ i, F i}
  {n s : I → ℕ} {c : ∀ i, Circuit (n i) (s i)}

theorem FieldTime.castBit (ops : FieldTime x f) {b : I → Bool}
    (bit : WordTime x (fun i => [b i])) :
    ValueTime x f (fun i => ((b i).toNat : F i)) := by
  refine (ValueTime.cond bit ops.one ops.zero).congr (fun _ => rfl) ?_
  intro i
  cases he : b i <;> simp [Bool.toNat,he]

theorem GridCircuitTime.vector (h : GridCircuitTime x c) (ops : FieldTime x f)
    {d : ∀ i, Fin (n i) → Bool} (hd : WordTime x (fun i => List.ofFn (d i))) :
    MapTime x (fun i => Numbering.fin (s i)) f
      (fun i => MatrixGate.vector (F i) (eval (c i) (d i))) := by
  refine MapTime.build _ (SizeTime.fin (circuitWord_gateCount_time h.word)) ops.size ?_
  intro J B _ y r j env hj
  exact (ops.pull r env).castBit ((h.pull r env).row
    (b := fun j => d (r j)) (env.trans (hd.reindex r)) hj)

theorem GridCircuitTime.inputIndex (h : GridCircuitTime x c) {a : ∀ i, Fin (n i)}
    (ha : ValueTime x (fun i => Numbering.fin (n i)) a) :
    ValueTime x (fun i => Numbering.fin (s i)) (fun i => (c i).input (a i)) :=
  circuitWord_inputAddress_time h.word a ha

theorem GridCircuitTime.mark (h : GridCircuitTime x c) (ops : FieldTime x f)
    {a : ∀ i, Fin (n i)} (ha : ValueTime x (fun i => Numbering.fin (n i)) a) (b : Bool) :
    ValueTime x (fun i => (f i).prod (f i))
      (fun i => MatrixGate.mark (F i) (c i) (a i) b) := by
  have out : ValueTime x (fun i => Numbering.fin (s i)) (fun i => (c i).output) :=
    circuitWord_output_time h.word
  have hit := ((h.inputIndex ha).eq out).truthAnd (WordTime.fixed x [truthBit (b = false)])
  exact (ops.castBit (b := fun _ => b) (WordTime.fixed x [b])).pair
    (ValueTime.iteProp hit ops.one ops.zero) ops.size

#print axioms FieldTime.castBit
#print axioms GridCircuitTime.vector
#print axioms GridCircuitTime.inputIndex
#print axioms GridCircuitTime.mark

end Andreev.Bit
