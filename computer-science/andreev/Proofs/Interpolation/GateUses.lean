import GatePins

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll

variable {n m : ℕ}

private theorem gateInputInjective (C : RawCircuit n m) : Function.Injective C.input := by
  intro a b hab
  have h := C.input_node a
  rw [hab, C.input_node b] at h
  cases h
  rfl

private theorem gateInputCount (C : RawCircuit n m) : n ≤ m := by
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective C.input (gateInputInjective C)

private theorem leftAddress_lt_of_tag (C : RawCircuit n m) (u : Fin m)
    (h : GateLeft (gateTag (C.node u)) = true) : (leftAddress C u).val < u.val := by
  cases hu : C.node u with
  | input a => simp [hu, gateTag, GateLeft] at h
  | constant b => simp [hu, gateTag, GateLeft] at h
  | unary l op => simp [leftAddress, hu, DG285.Grid.predecessor]
  | binary l r op => simp [leftAddress, hu, DG285.Grid.predecessor]

private theorem rightAddress_lt_of_tag (C : RawCircuit n m) (u : Fin m)
    (h : GateRight (gateTag (C.node u)) = true) : (rightAddress C u).val < u.val := by
  cases hu : C.node u with
  | input a => simp [hu, gateTag, GateRight] at h
  | constant b => simp [hu, gateTag, GateRight] at h
  | unary l op => simp [hu, gateTag, GateRight] at h
  | binary l r op => simp [rightAddress, hu, DG285.Grid.predecessor]

/-- Each primary input, gate argument, or final copy reads an earlier port. -/
theorem gateNeed_forward {s : ℕ} {C : RawCircuit n m} (hm : m ≤ s) {i j : ℕ}
    (h : gateNeed s C i j) : i < j := by
  rcases h with ⟨a, rfl, rfl⟩ | ⟨u, hL, rfl, rfl⟩ | ⟨u, hR, rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hn := gateInputCount C
    have ha := a.isLt
    omega
  · have hlt := leftAddress_lt_of_tag C u hL
    omega
  · have hlt := rightAddress_lt_of_tag C u hR
    omega
  · have hout := C.output.isLt
    omega

private theorem no_left_at_input (C : RawCircuit n m) (a : Fin n) :
    GateLeft (gateTag (C.node (C.input a))) = false := by
  simp [C.input_node, gateTag, GateLeft]

/-- Every listening port has a unique producer. The two arguments of a
binary gate use different listening ports, even with a common producer. -/
theorem gateNeed_incoming {s : ℕ} {C : RawCircuit n m} (hm : m ≤ s) {i j k : ℕ}
    (hi : gateNeed s C i k) (hj : gateNeed s C j k) : i = j := by
  rcases hi with ⟨a, rfl, ha⟩ | ⟨u, hL, rfl, hu⟩ | ⟨u, _, rfl, hu⟩ | ⟨rfl, ho⟩ <;>
    rcases hj with ⟨b, rfl, hb⟩ | ⟨v, hL', rfl, hv⟩ | ⟨v, _, rfl, hv⟩ | ⟨rfl, ho'⟩
  all_goals try omega
  · have hab : C.input a = C.input b := Fin.ext (by omega)
    rw [gateInputInjective C hab]
  · have hav : C.input a = v := Fin.ext (by omega)
    rw [← hav, no_left_at_input C a] at hL'
    contradiction
  · have hbu : C.input b = u := Fin.ext (by omega)
    rw [← hbu, no_left_at_input C b] at hL
    contradiction
  · have huv : u = v := Fin.ext (by omega)
    rw [huv]
  · have huv : u = v := Fin.ext (by omega)
    rw [huv]

/-- A listening port cannot also be the producer of a requested signal. -/
theorem gateNeed_separate {s : ℕ} {C : RawCircuit n m} (hm : m ≤ s) {i j k : ℕ}
    (hi : gateNeed s C i j) : ¬ gateNeed s C j k := by
  intro hj
  have hn := gateInputCount C
  have hListen : 4*s ≤ j ∧ j % 4 ≠ 2 := by
    rcases hi with ⟨a, _, rfl⟩ | ⟨u, _, _, rfl⟩ | ⟨u, _, _, rfl⟩ | ⟨_, rfl⟩ <;> omega
  rcases hj with ⟨a, rfl, _⟩ | ⟨u, _, rfl, _⟩ | ⟨u, _, rfl, _⟩ | ⟨rfl, _⟩ <;> omega

/-- The gate requests restricted to the available root ports. -/
def gateUses {n m : ℕ} (s w : ℕ) (C : RawCircuit n m) (hm : m ≤ s) : PortUses (4*w) where
  needs i j := gateNeed s C i.val j.val
  forward _ _ h := gateNeed_forward hm h
  incoming _ _ _ hi hj := Fin.ext (gateNeed_incoming hm hi hj)
  separate _ _ _ h := gateNeed_separate hm h

#print axioms gateNeed_forward
#print axioms gateNeed_incoming
#print axioms gateNeed_separate
#print axioms gateUses

end Andreev.Bit
