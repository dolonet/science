import PanelBudget

namespace Andreev.Bit

theorem standard_panel_room {s m : ℕ} (hs : 2 ≤ s) (h : 2^40 * s ≤ 2^m) :
    networkDepth s + 12 ≤ m ∧ 32 * packSlots (networkDepth s) + 5 ≤ m ∧
      4 * (808500 * s) ≤ 2^m := by
  have powBound : 2^(networkDepth s + 38) ≤ 2^m := by
    rw [pow_add]
    calc
      _ ≤ (4 * s) * 2^38 := Nat.mul_le_mul_right _ (network_small hs)
      _ = 2^40 * s := by ring
      _ ≤ _ := h
  have depthBound : networkDepth s + 38 ≤ m := by
    by_contra! hlt
    exact (not_lt_of_ge powBound) (pow_lt_pow_right (by decide) hlt)
  have slotsBound := packSlots_room (networkDepth s)
  refine ⟨by omega, by omega, ?_⟩
  exact (show 4 * (808500 * s) ≤ 2^40 * s by omega).trans h

theorem panel_direct_caps {s l k q : ℕ} (hs : 2 ≤ s) (hl : l ≤ 808500 * s)
    (low : 2^40 * s ≤ k) (high : 2^40 * s ≤ q - k) :
    3 * l ≤ k + 1 ∧ k + 1 + l ≤ q := by
  omega

theorem panel_control_caps {s m l k q : ℕ} (hs : 2 ≤ s) (hm : 1 ≤ m)
    (hl : l ≤ 808500 * s) (low : 2^40 * s ≤ k) (high : 2^40 * s * m ≤ q - k) :
    3 * l ≤ k + 1 ∧ k + 1 + (4 * l - s) * m ≤ q + l := by
  have gap : (4 * l - s) + 1 ≤ 2^40 * s := by omega
  have room := (Nat.mul_le_mul_right m gap).trans high
  rw [Nat.add_mul, Nat.one_mul] at room
  have slack : m ≤ q - k := (Nat.le_add_left m _).trans room
  omega

end Andreev.Bit

#print axioms Andreev.Bit.standard_panel_room
#print axioms Andreev.Bit.panel_direct_caps
#print axioms Andreev.Bit.panel_control_caps
