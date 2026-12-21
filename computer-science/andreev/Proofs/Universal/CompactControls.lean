import CompactMask
import CompactEnds
import SwapWrite

namespace Andreev.Bit.Compact

variable {s d h v : ℕ}

def parentBlock (j : Fin (portWidth h)) : Fin (2^(h+1)) :=
  ⟨j.val/2, by
    have := j.isLt
    unfold portWidth at this
    rw [pow_succ]
    omega⟩

theorem block_pair (j : Fin (portWidth h)) :
    blockPair (parentBlock j) (pair j) = j := by
  apply Fin.ext
  change 2*(j.val/2)+j.val%2 = j.val
  omega

variable (big : 2*s < 2^d) (P : SwapNetwork)
  (op : ℕ → Bool → Bool → Bool) (pad flip : Fin s → Bool)

theorem read_inner (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (j : Fin (portWidth h)) (k : Fin 3) :
    write big P op pad flip (.inl (inner ht vt j,pairKey (pair j) k)) =
      innerControl P h v j k := by
  have eq := write_inner big P op pad flip ht ⟨v,vt⟩ (parentBlock j) (pair j) k
  rw [block_pair] at eq
  exact eq

theorem read_mask (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (j : Fin (portWidth h)) (t : Bool) :
    (panel (write big P op pad flip)).invert ht vt b j t =
      innerMask P h v j b t := by
  rw [panel_mask big]
  have eq := write_mask big P op pad flip ht ⟨v,vt⟩ (parentBlock j) b (pair j) t
  rw [block_pair] at eq
  exact eq

theorem read_leaf (vt : v < 2^(d-0)) (i : Fin (portWidth 0)) :
    (panel (write big P op pad flip)).code (atLane (Nat.zero_le d) vt i) false =
      P.toPort.ret 0 v i := by
  rw [panel_leaf big]
  have eq (k : Fin (swapLeafWidth i)) :=
    write_leaf big P op pad flip ⟨v,vt⟩ i k
  simp only [tip,eq]
  rfl

theorem read_return (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (i : Fin (portWidth (h+1))) :
    (panel (write big P op pad flip)).code (atLane ht vt i) false =
      P.toPort.ret (h+1) v i := by
  let j := halfIndex (portWidth_succ h) i
  have r : (⟨(atLane ht vt i).place.2.val/2,by omega⟩ : Fin 2) = pair j := by
    apply Fin.ext
    change i.val % 4 / 2 = i.val / 2 % 2
    omega
  have e : (atLane ht vt i).place.2.val % 2 = i.val % 2 := by
    change i.val%4%2 = i.val%2
    omega
  rw [panel_inner big]
  simp only [gateCode,e,r,read_inner,SwapNetwork.toPort,SwapNetwork.internalCode,
    innerControl, Bool.false_eq_true, if_false, decide_eq_true_eq]
  rfl

theorem read_send (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (j : Fin (portWidth h)) :
    (panel (write big P op pad flip)).code (parentPort ht vt b j) true =
      P.toPort.send h v b j := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  let i : Fin (portWidth (h+1)) :=
    ⟨2*j.val + b.toNat,by rw [portWidth_succ]; omega⟩
  have r : (⟨(atLane ht vt i).place.2.val/2,by omega⟩ : Fin 2) = pair j := by
    apply Fin.ext
    change (2*j.val+b.toNat)%4/2 = j.val%2
    omega
  have e : decide ((atLane ht vt i).place.2.val%2=1) = b := by
    change decide ((2*j.val+b.toNat)%4%2=1) = b
    cases b
    · exact decide_eq_false (by change ¬ (2*j.val+0)%4%2=1; omega)
    · exact decide_eq_true (by change (2*j.val+1)%4%2=1; omega)
  have he : halfIndex (portWidth_succ h) i = j := by
    apply Fin.ext
    change (2*j.val+b.toNat)/2=j.val
    omega
  change (panel (write big P op pad flip)).code (atLane ht vt i) true = _
  rw [panel_inner big]
  simp only [gateCode,if_true,e,r,he,read_inner]
  rfl

#print axioms read_inner
#print axioms read_mask
#print axioms read_leaf
#print axioms read_return
#print axioms read_send

end Andreev.Bit.Compact
