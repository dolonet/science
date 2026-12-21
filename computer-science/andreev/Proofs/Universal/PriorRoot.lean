import PriorSignals

namespace Andreev.Bit

variable {s d k : ℕ} {p : Panel d} {x : Fin s → Bool} {S R : Lane d → Bool}

theorem Wiring.priorRoot (w : Wiring (p.program s) x S R) (big : 2*s < 2^d)
    (j : Fin (portWidth d)) (hk : sourceKey d d j.val = k) :
    let a := Lane.root j
    let z := priorRecord k S R
    rootRule s (z a.cell) (observed z x p a.cell) j ↔ S a = false := by
  dsimp only
  have rule := rootRule_iff (priorRecord k S R) x p big j
  dsimp only at rule
  rw [rule, (prior_read k S R).1, (prior_read k S R).2]
  have own : laneTop (priorS k S) j = false := by
    change (if sourceKey d d j.val < k then S (Lane.root j) else false) = false
    simp [hk]
  have earlier (i : Fin (portWidth d)) (hi : i.val ≤ j.val) :
      laneTop (priorR k R) i = laneTop R i := by
    change (if returnKey d d i.val < k then R (Lane.root i) else false) = _
    have order : returnKey d d i.val ≤ returnKey d d j.val := by
      unfold returnKey
      gcongr
    rw [if_pos (hk ▸ order.trans_lt (returnKey_lt_sourceKey d d j.val le_rfl))]
    rfl
  have evalEq :
      rootSource ((p.program s).read x) (p.program s).op (laneTop (priorR k R)) j =
        rootSource ((p.program s).read x) (p.program s).op (laneTop R) j := by
    unfold rootSource
    split
    · rfl
    · split
      · exact earlier j le_rfl
      · split
        · rw [earlier _ (by dsimp; omega), earlier _ (by dsimp; omega)]
        · rfl
  rw [own, evalEq, ← w.top j]
  exact eq_comm

end Andreev.Bit

#print axioms Andreev.Bit.Wiring.priorRoot
