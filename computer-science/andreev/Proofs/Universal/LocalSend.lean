import ReadPanel

namespace Andreev.Bit

variable {s d h v : ℕ}

def sendRule (r : SiteRecord d) (y : SiteView d) (ht : h+1 ≤ d)
    (vt : v < 2^(d-(h+1))) (b : Bool) (j : Fin (portWidth h)) : Prop :=
  localChild y ht vt false b j =
    sendBit (portWidth_succ h) (localSlice r ht vt false) j
      (localCode y (parentPort ht vt b j) true)

theorem sendRule_iff (z : Records d) (x : Fin s → Bool) (p : Panel d)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (b : Bool) (j : Fin (portWidth h)) :
    let a := parentPort ht vt b j
    sendRule (z a.cell) (observed z x p a.cell) ht vt b j ↔
      laneSlice (readSignal z false) (Nat.le_of_succ_le ht) (portPath_valid ht vt b) j =
        (p.program s).graph.toChild h v (laneSlice (readSignal z false) ht vt) b j := by
  dsimp only
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  have child : (parentPort ht vt b j).child (Nat.zero_lt_succ h) b = childPort ht vt b j := by
    apply Lane.ext
    · simp [Lane.child, parentPort, childPort, atLane]
    · rfl
    · change (2*j.val + b.toNat)/2 = j.val
      omega
  have childCell : (childPort ht vt b j).cell = (parentPort ht vt b j).cell.next b := by
    rw [← child, Lane.child_cell]
  have left : localSlice (z (parentPort ht vt b j).cell) ht vt false
      (halfLeft (portWidth_succ h) j) =
      laneSlice (readSignal z false) ht vt (halfLeft (portWidth_succ h) j) := by
    apply localSlice_eq
    change (2*j.val + b.toNat)/4 = (2*j.val)/4
    omega
  have right : localSlice (z (parentPort ht vt b j).cell) ht vt false
      (halfRight (portWidth_succ h) j) =
      laneSlice (readSignal z false) ht vt (halfRight (portWidth_succ h) j) := by
    apply localSlice_eq
    change (2*j.val + b.toNat)/4 = (2*j.val + 1)/4
    omega
  have ok : h+1 ≤ d ∧ v < 2^(d-(h+1)) := ⟨ht, vt⟩
  simp only [sendRule, observed_code, PortNetwork.toChild, Panel.program, dif_pos ok,
    localChild, observed, signalPanel, ← childCell, sendBit, left, right, Panel.invert]
  have transfer (source inversion selected : Bool) :
      xor source inversion = selected ↔ source = xor selected inversion := by
    cases source <;> cases inversion <;> cases selected <;> decide
  exact transfer _ _ _

end Andreev.Bit

#print axioms Andreev.Bit.sendRule
#print axioms Andreev.Bit.sendRule_iff
