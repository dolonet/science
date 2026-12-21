import PriorSignals

namespace Andreev.Bit

variable {s d h v k : ℕ} {p : Panel d} {x : Fin s → Bool} {S R : Lane d → Bool}

theorem Wiring.priorSend (w : Wiring (p.program s) x S R) (ht : h+1 ≤ d)
    (vt : v < 2^(d-(h+1))) (b : Bool) (j : Fin (portWidth h))
    (hk : sourceKey d h j.val = k) :
    let a := parentPort ht vt b j
    let z := priorRecord k S R
    sendRule (z a.cell) (observed z x p a.cell) ht vt b j ↔
      S (childPort ht vt b j) = false := by
  dsimp only
  have check := sendRule_iff (priorRecord k S R) x p ht vt b j
  dsimp only at check
  rw [check, (prior_read k S R).1]
  have target : laneSlice (priorS k S) (Nat.le_of_succ_le ht) (portPath_valid ht vt b) j =
      false := by
    change (if sourceKey d h j.val < k then S (childPort ht vt b j) else false) = false
    simp [hk]
  have earlier (i : Fin (portWidth (h+1))) (hi : i.val / 2 = j.val) :
      laneSlice (priorS k S) ht vt i = laneSlice S ht vt i := by
    have order := sourceKey_lt_parent d h i.val ht
    rw [hi, hk] at order
    exact if_pos order
  have link : S (childPort ht vt b j) = (p.program s).graph.toChild h v
      (laneSlice S ht vt) b j := congrFun (w.down h ht v vt b) j
  rw [target, link]
  unfold PortNetwork.toChild sendBit
  have left : (halfLeft (portWidth_succ h) j).val / 2 = j.val := by
    change 2*j.val/2 = j.val
    omega
  have right : (halfRight (portWidth_succ h) j).val / 2 = j.val := by
    change (2*j.val+1)/2 = j.val
    omega
  rw [earlier _ left, earlier _ right]
  exact eq_comm

theorem childPort_cover (a : Lane d) (lt : a.h < d) :
    ∃ (v : ℕ) (vt : v < 2^(d-(a.h+1))) (b : Bool), a = childPort lt vt b a.index := by
  refine ⟨a.v / 2, (a.parent lt false).path, decide (a.v % 2 = 1), ?_⟩
  apply Lane.ext
  · rfl
  · change a.v = 2 * (a.v / 2) + (decide (a.v % 2 = 1)).toNat
    exact congrArg Lane.v (a.child_parent lt false).symm
  · rfl

end Andreev.Bit

#print axioms Andreev.Bit.Wiring.priorSend
#print axioms Andreev.Bit.childPort_cover
