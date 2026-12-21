import CircuitWord
import FilterTime

namespace Andreev.Bit

open Andreev.Unroll Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)} {j : ∀ i, Fin (m i)}

theorem input_of_tag {p q : ℕ} (c : RawCircuit p q) (a : Fin q)
    (h : gateTag (c.node a) = .inl ()) : ∃ t, c.node a = .input t := by
  cases he : c.node a <;> simp [he,gateTag] at h ⊢

theorem WordTime.inputSource (h : WordTime x (fun i => circuitWord (C i)))
    (pos : WordTime x (fun i => marks (j i).val))
    {a : ∀ i, Fin (n i)} (hit : ∀ i, (C i).node (j i) = .input (a i)) :
    ValueTime x (fun i => Numbering.fin (n i)) a := by
  have t : MapTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (m i))
      (fun i => (C i).input) := h.right.right.right.right
  refine t.preimage (circuitWord_inputCount_time h) (circuitWord_gateCount_time h) ?_ ?_
  · intro i a b hab
    have e := (C i).input_node a
    rw [hab,(C i).input_node] at e
    cases e
    rfl
  · exact pos.congr (fun _ => rfl) (fun i => congrArg (fun z : Fin (m i) => marks z.val)
      ((C i).node_input (j i) (a i) (hit i)))

def usesLeft : GateTag → Bool
  | .inr (.inr _) => true
  | _ => false

def usesRight : GateTag → Bool
  | .inr (.inr (.inr _)) => true
  | _ => false

def gateBit (a b : Bool) : GateTag → Bool
  | .inl _ => false
  | .inr (.inl v) => v
  | .inr (.inr (.inl (l,r))) => if a then r else l
  | .inr (.inr (.inr (w,z,u,v))) => if a then (if b then v else u) else (if b then z else w)

#print axioms input_of_tag
#print axioms WordTime.inputSource
#print axioms usesLeft
#print axioms usesRight
#print axioms gateBit

end Andreev.Bit
