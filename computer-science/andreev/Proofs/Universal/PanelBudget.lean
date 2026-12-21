import SitePanel
import NetworkDepth

namespace Andreev.Bit

def switchCount (d : ℕ) := (siteNumber d).size * (panelNumber d).size

theorem switchCount_eq (d : ℕ) :
    switchCount d = 2^d * 64 * (32 * packSlots d + 5) := by
  rw [switchCount, panel_width]
  rfl

theorem card_packSite_panelBit (d : ℕ) :
    Fintype.card (PackSite d × PanelBit d) = switchCount d := by
  let numbering := (siteNumber d).prod (panelNumber d)
  exact (Fintype.card_congr numbering.elem.symm).trans (Fintype.card_fin _)

theorem switchCount_upper {s : ℕ} (hs : 2 ≤ s) :
    switchCount (networkDepth s) ≤ 10240 * (s * (Nat.log 2 s + 1)) := by
  have width : 32 * packSlots (networkDepth s) + 5 ≤ 40 * (Nat.log 2 s + 1) := by
    have room := packSlots_room (networkDepth s)
    unfold networkDepth at room ⊢
    omega
  calc
    switchCount (networkDepth s) = 2^networkDepth s * 64 *
        (32 * packSlots (networkDepth s) + 5) := switchCount_eq _
    _ ≤ (4*s) * 64 * (40 * (Nat.log 2 s + 1)) :=
      Nat.mul_le_mul (Nat.mul_le_mul_right 64 (network_small hs)) width
    _ = _ := by ring

theorem switchCount_lower {s : ℕ} (hs : 2 ≤ s) :
    s * (Nat.log 2 s + 1) ≤ switchCount (networkDepth s) := by
  have sites : s ≤ 2^networkDepth s := by
    have big := network_big s
    omega
  have width : Nat.log 2 s + 1 ≤ 64 * (32 * packSlots (networkDepth s) + 5) := by
    unfold packSlots networkDepth
    omega
  rw [switchCount_eq, Nat.mul_assoc]
  exact Nat.mul_le_mul sites width

end Andreev.Bit

#print axioms Andreev.Bit.switchCount_eq
#print axioms Andreev.Bit.card_packSite_panelBit
#print axioms Andreev.Bit.switchCount_upper
#print axioms Andreev.Bit.switchCount_lower
