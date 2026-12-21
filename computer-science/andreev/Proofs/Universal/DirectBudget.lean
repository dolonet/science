import PanelRoom
import PanelLength
import RawCircuit

namespace Andreev.Bit

theorem direct_budget {s m k q : ℕ} (hs : 2 ≤ s)
    (wide : 2^40 * s ≤ 2^m) (low : 2^40 * s ≤ k)
    (high : 2^40 * s ≤ q - k) :
    2*s < 2^networkDepth s ∧ networkDepth s + 12 ≤ m ∧
    32*packSlots (networkDepth s) + 5 ≤ m ∧
    4*panelLength s (networkDepth s) ≤ 2^m ∧
    panelLength s (networkDepth s) ≤ k+1 ∧
    2*panelLength s (networkDepth s) + (k+1) ≤ q + panelLength s (networkDepth s) ∧
    k < q := by
  obtain ⟨depth, slots, field⟩ := standard_panel_room hs wide
  have length := panelLength_bound hs
  obtain ⟨cap, room⟩ := panel_direct_caps hs length low high
  exact ⟨network_big s, depth, slots, (Nat.mul_le_mul_left 4 length).trans field,
    by omega, by omega, by omega⟩

theorem circuit_input_bound {n g s : ℕ} (C : Andreev.Network.RawCircuit n g) (hg : g ≤ s) :
    n ≤ s := by
  have injective : Function.Injective C.input := by
    intro a b eq
    have h := C.input_node a
    rw [eq, C.input_node b] at h
    cases h
    rfl
  exact (show n ≤ g by simpa using Fintype.card_le_of_injective C.input injective).trans hg

end Andreev.Bit

#print axioms Andreev.Bit.direct_budget
#print axioms Andreev.Bit.circuit_input_bound
