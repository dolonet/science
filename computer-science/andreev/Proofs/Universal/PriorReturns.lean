import PriorSignals

namespace Andreev.Bit

variable {s d h v k : ℕ} {p : Panel d} {x : Fin s → Bool} {S R : Lane d → Bool}

theorem Wiring.priorLeaf (w : Wiring (p.program s) x S R)
    (vt : v < 2^(d-0)) (j : Fin (portWidth 0)) (hk : returnKey d 0 j.val = k) :
    let a := atLane (Nat.zero_le d) vt j
    let z := priorRecord k S R
    leafRule (z a.cell) (observed z x p a.cell) vt j ↔ R a = false := by
  dsimp only
  have rule := leafRule_iff (priorRecord k S R) x p vt j
  dsimp only at rule
  rw [rule, (prior_read k S R).1, (prior_read k S R).2]
  have output := w.up.leaf v vt j
  have previous (i : Fin (portWidth 0)) (hi : i.val < j.val) :
      laneSlice (priorS k S) (Nat.zero_le d) vt i = laneSlice S (Nat.zero_le d) vt i := by
    have earlier := sourceKey_lt_returnKey_of_lt d 0 i.val j.val hi
    rw [hk] at earlier
    simp only [laneSlice, priorS, atLane, if_pos earlier]
  have current : laneSlice (priorR k R) (Nat.zero_le d) vt j = false := by
    simp [laneSlice, priorR, atLane, hk]
  rw [current, ← show laneSlice R (Nat.zero_le d) vt j = R (atLane (Nat.zero_le d) vt j) from rfl,
    output, eq_comm (a := false)]
  unfold leafBit
  split
  next guard =>
    rw [previous _ (by change _ - 1 < j.val; omega)]
  next => rfl

theorem Wiring.priorNode (w : Wiring (p.program s) x S R)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (j : Fin (portWidth (h+1)))
    (hk : returnKey d (h+1) j.val = k) :
    let a := atLane ht vt j
    let z := priorRecord k S R
    nodeRule (z a.cell) (observed z x p a.cell) ht vt j ↔ R a = false := by
  dsimp only
  have rule := nodeRule_iff (priorRecord k S R) x p ht vt j
  dsimp only at rule
  rw [rule, (prior_read k S R).1, (prior_read k S R).2]
  have output := w.up.node h ht v vt j
  have previous (hj : j.val % 2 = 1) :
      laneSlice (priorS k S) ht vt (halfLeft (portWidth_succ h) (halfIndex (portWidth_succ h) j)) =
        laneSlice S ht vt (halfLeft (portWidth_succ h) (halfIndex (portWidth_succ h) j)) := by
    have earlier := sourceKey_lt_returnKey_of_lt d (h+1) (2 * (j.val / 2)) j.val (by omega)
    rw [hk] at earlier
    simp only [laneSlice, priorS, atLane, halfLeft, halfIndex, if_pos earlier]
  have child (b : Bool) :
      laneSlice (priorR k R) (Nat.le_of_succ_le ht) (portPath_valid ht vt b)
          (halfIndex (portWidth_succ h) j) =
        laneSlice R (Nat.le_of_succ_le ht) (portPath_valid ht vt b)
          (halfIndex (portWidth_succ h) j) := by
    have earlier := returnKey_parent_lt d h j.val ht
    rw [hk] at earlier
    simp only [laneSlice, priorR, atLane, halfIndex, if_pos earlier]
  have current : laneSlice (priorR k R) ht vt j = false := by
    simp [laneSlice, priorR, atLane, hk]
  rw [current, ← show laneSlice R ht vt j = R (atLane ht vt j) from rfl, output,
    eq_comm (a := false)]
  unfold returnBit
  split
  next guard => rw [previous guard.2]
  next =>
    split
    next => simp only [child false]
    next =>
      split
      next => simp only [child true]
      next => rfl

#print axioms Andreev.Bit.Wiring.priorLeaf
#print axioms Andreev.Bit.Wiring.priorNode

end Andreev.Bit
