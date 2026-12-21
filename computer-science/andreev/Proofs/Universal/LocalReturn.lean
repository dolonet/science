import ReadPanel

namespace Andreev.Bit

variable {s d h v : ℕ}

def leafRule (r : SiteRecord d) (y : SiteView d) (vt : v < 2^(d-0)) (j : Fin (portWidth 0)) :
    Prop :=
  localSlice r (Nat.zero_le d) vt true j =
    leafBit (localSlice r (Nat.zero_le d) vt false) j
      (localCode y (atLane (Nat.zero_le d) vt j) false)

def nodeRule (r : SiteRecord d) (y : SiteView d) (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (j : Fin (portWidth (h+1))) : Prop :=
  localSlice r ht vt true j =
    returnBit (portWidth_succ h) (localSlice r ht vt false) (localChild y ht vt true) j
      (localCode y (atLane ht vt j) false)

theorem leafRule_iff (z : Records d) (x : Fin s → Bool) (p : Panel d)
    (vt : v < 2^(d-0)) (j : Fin (portWidth 0)) :
    let a := atLane (Nat.zero_le d) vt j
    leafRule (z a.cell) (observed z x p a.cell) vt j ↔
      laneSlice (readSignal z true) (Nat.zero_le d) vt j =
        leafBit (laneSlice (readSignal z false) (Nat.zero_le d) vt) j
          ((p.program s).graph.ret 0 v j) := by
  have source : localSlice (z (atLane (Nat.zero_le d) vt j).cell) (Nat.zero_le d) vt false =
      laneSlice (readSignal z false) (Nat.zero_le d) vt := by
    funext i
    apply localSlice_eq
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    omega
  dsimp only [leafRule]
  rw [observed_code,source]
  simp only [Panel.program,dif_pos (And.intro (Nat.zero_le d) vt)]
  rfl

theorem nodeRule_iff (z : Records d) (x : Fin s → Bool) (p : Panel d)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (j : Fin (portWidth (h+1))) :
    let a := atLane ht vt j
    nodeRule (z a.cell) (observed z x p a.cell) ht vt j ↔
      laneSlice (readSignal z true) ht vt j =
        returnBit (portWidth_succ h) (laneSlice (readSignal z false) ht vt)
          (fun b i => xor (laneSlice (readSignal z true) (Nat.le_of_succ_le ht)
            (portPath_valid ht vt b) i) ((p.program s).graph.up h v b i))
          j ((p.program s).graph.ret (h+1) v j) := by
  let k := halfIndex (portWidth_succ h) j
  have same (b : Bool) : (parentPort ht vt b k).cell = (atLane ht vt j).cell := by
    apply same_cell ht vt
    change (2*(j.val/2) + b.toNat)/4 = j.val/4
    have : b.toNat ≤ 1 := by cases b <;> decide
    omega
  have child (b : Bool) : (atLane ht vt j).cell.next b = (childPort ht vt b k).cell := by
    rw [← Lane.child_cell _ (show 0 < (atLane ht vt j).h from Nat.zero_lt_succ h)]
    rfl
  have previous : j.val/4 = (halfLeft (portWidth_succ h) k).val/4 := by
    change j.val/4 = 2*(j.val/2)/4
    omega
  dsimp only [nodeRule]
  rw [observed_code]
  simp only [Panel.program, dif_pos (And.intro ht vt), returnBit,
    localSlice_eq z ht vt false previous]
  simp only [localChild,observed,signalPanel,Panel.invert,child,same]
  rfl

#print axioms leafRule_iff
#print axioms nodeRule_iff

end Andreev.Bit
