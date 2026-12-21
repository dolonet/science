import PanelRoom
import PanelLength

namespace Andreev.Bit

theorem standard_trace_bounds {s m k q : ℕ} (hs : 2 ≤ s)
    (wide : 2^40 * s ≤ 2^m) (low : 2^40 * s ≤ k)
    (high : 2^40 * s * m ≤ q - k) :
    2*s < 2^networkDepth s ∧ 2^networkDepth s ≤ 6*s ∧
    networkDepth s + 12 ≤ m ∧ 32*packSlots (networkDepth s) + 5 ≤ m ∧
    4*panelLength s (networkDepth s) ≤ 2^m ∧
    3*panelLength s (networkDepth s) ≤ k+1 ∧
    k+1 + (4*panelLength s (networkDepth s)-s)*m ≤
      q + panelLength s (networkDepth s) ∧ k < q := by
  obtain ⟨depth, slots, fieldRoom⟩ := standard_panel_room hs wide
  have hm : 1 ≤ m := by omega
  have lengthBound := panelLength_bound hs
  obtain ⟨lowerCap, upperCap⟩ := panel_control_caps hs hm lengthBound low high
  have gap : 0 < 2^40 * s * m := by positivity
  exact ⟨network_big s, (network_small hs).trans (by omega), depth, slots,
    (Nat.mul_le_mul_left 4 lengthBound).trans fieldRoom, lowerCap, upperCap, by omega⟩

end Andreev.Bit

#print axioms Andreev.Bit.standard_trace_bounds
