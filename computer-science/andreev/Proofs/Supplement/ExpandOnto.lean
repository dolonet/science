import CompactControls

namespace Andreev.Bit.Compact

variable {s d h : ℕ}

/-- Read a coefficient of a non-leaf block when the supplied height and
path belong to the network. All other entries of the infinite record are free. -/
private def recoverInner (p : Program s d) (h v : ℕ) (j : Fin (portWidth h))
    (lookup : Inner d → Fin 2 → Tap s d) : Bool :=
  if ht : h+1 ≤ d then
    if vt : v < 2^(d-(h+1)) then p (lookup (inner ht vt j) (pair j))
    else false
  else false

private noncomputable def recoverNetwork (p : Program s d) : SwapNetwork where
  lambda h v j := recoverInner p h v j (fun a r => .inl (a,pairKey r 0))
  rho h v j := recoverInner p h v j (fun a r => .inl (a,pairKey r 1))
  tau h v j := recoverInner p h v j (fun a r => .inl (a,pairKey r 2))
  leaf v _i k :=
    if vt : v < 2^(d-0) then p (.inr (.inr (.inl (tip vt,leafKey k)))) else false
  up h v b j := recoverInner p h v j (fun a r => .inr (.inl (a,b,r,true)))
  down h v b j := recoverInner p h v j (fun a r => .inr (.inl (a,b,r,false)))

private def recoverOp (p : Program s d) (j : ℕ) (x y : Bool) : Bool :=
  if h : s ≤ j ∧ j ≤ 2*s then p (.inr (.inr (.inr (.inl (⟨j-s,by omega⟩,x,y)))))
  else false

private theorem innerAt_onto (a : Inner d) :
    ∃ (h : ℕ) (ht : h+1 ≤ d) (v : Fin (2^(d-(h+1)))) (i : Fin (2^(h+1))),
      innerAt ht v i = a := by
  let h := d-a.1.val-1
  have ht : h+1 ≤ d := by have := a.1.isLt; dsimp [h]; omega
  obtain ⟨⟨v,i⟩,eq⟩ := (blockEquiv ht).surjective a.2
  refine ⟨h,ht,v,i,Prod.ext (Fin.ext ?_) eq⟩
  have ha := a.1.isLt
  change d-(h+1) = a.1.val
  dsimp [h]
  omega

private theorem inner_blockPair (ht : h+1 ≤ d) (v : Fin (2^(d-(h+1))))
    (i : Fin (2^(h+1))) (r : Fin 2) :
    inner ht v.isLt (blockPair i r) = innerAt ht v i := by
  apply Prod.ext
  · rfl
  · apply Fin.ext
    rw [innerAt, blockEquiv_apply]
    change blockWord d (h+1) v.val ((2*i.val+r.val)/2) = blockWord d (h+1) v.val i.val
    have hr := r.isLt
    rw [show (2*i.val+r.val)/2 = i.val by omega]

private theorem pair_blockPair (i : Fin (2^(h+1))) (r : Fin 2) :
    pair (blockPair i r) = r := by
  apply Fin.ext
  change (2*i.val+r.val)%2 = r.val
  have hr := r.isLt
  omega

private theorem pairKey_onto (k : Fin 6) : ∃ (r : Fin 2) (t : Fin 3), pairKey r t = k := by
  refine ⟨⟨k.val/3, by omega⟩,⟨k.val%3,by omega⟩,Fin.ext ?_⟩
  change 3*(k.val/3) + k.val%3 = k.val
  omega

private theorem leafKey_onto :
    ∀ k : Fin 5, ∃ (i : Fin 4) (t : Fin (swapLeafWidth i)), leafKey t = k := by decide

private theorem tip_onto (w : Fin (2^d)) : ∃ (v : Fin (2^(d-0))), tip v.isLt = w := by
  obtain ⟨⟨v,k⟩,eq⟩ := (blockEquiv (Nat.zero_le d)).surjective w
  have hk : k = 0 := Fin.ext (by have := k.isLt; simp at *)
  exact ⟨v, by simpa [tip, hk] using eq⟩

private theorem recover_control (p : Program s d) (ht : h+1 ≤ d)
    (v : Fin (2^(d-(h+1)))) (i : Fin (2^(h+1))) (r : Fin 2) (t : Fin 3) :
    innerControl (recoverNetwork p) h v.val (blockPair i r) t =
      p (.inl (innerAt ht v i,pairKey r t)) := by
  fin_cases t <;>
    simp [innerControl, recoverNetwork, recoverInner, ht, v.isLt, inner_blockPair, pair_blockPair]

private theorem recover_mask (p : Program s d) (ht : h+1 ≤ d)
    (v : Fin (2^(d-(h+1)))) (i : Fin (2^(h+1))) (r : Fin 2) (b t : Bool) :
    innerMask (recoverNetwork p) h v.val (blockPair i r) b t =
      p (.inr (.inl (innerAt ht v i,b,r,t))) := by
  cases t <;>
    simp [innerMask, recoverNetwork, recoverInner, ht, v.isLt, inner_blockPair, pair_blockPair]

/-- Every assignment to the compact program coordinates is a setting of the
swaps, local wires, masks, leaf controls, and root operations. -/
theorem write_surjective (big : 2*s < 2^d) (p : Program s d) :
    ∃ (P : SwapNetwork) (op : ℕ → Bool → Bool → Bool) (pad flip : Fin s → Bool),
      write big P op pad flip = p := by
  let pad (i : Fin s) := p (.inr (.inr (.inr (.inr (i,false)))))
  let flip (i : Fin s) := p (.inr (.inr (.inr (.inr (i,true)))))
  refine ⟨recoverNetwork p,recoverOp p,pad,flip,funext fun j => ?_⟩
  rcases j with ⟨a,k⟩ | ⟨a,b,r,t⟩ | ⟨w,k⟩ | ⟨i,x,y⟩ | ⟨i,(_|_)⟩
  · obtain ⟨h,ht,v,i,rfl⟩ := innerAt_onto a
    obtain ⟨r,t,rfl⟩ := pairKey_onto k
    rw [write_inner, recover_control]
  · obtain ⟨h,ht,v,i,rfl⟩ := innerAt_onto a
    rw [write_mask, recover_mask]
  · obtain ⟨v,rfl⟩ := tip_onto w
    obtain ⟨i,t,rfl⟩ := leafKey_onto k
    rw [show tip v.isLt = blockEquiv (Nat.zero_le d) (v,0) from rfl, write_leaf]
    simp [recoverNetwork, v.isLt, tip]
  · rw [write_op]
    have hi := i.isLt
    simp [recoverOp, show s+i.val ≤ 2*s by omega]
  · rfl
  · rfl

end Andreev.Bit.Compact

#print axioms Andreev.Bit.Compact.write_surjective
