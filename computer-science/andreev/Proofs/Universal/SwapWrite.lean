import CompactPanel
import BlockBijective

namespace Andreev.Bit.Compact

variable {s d h : ℕ}

noncomputable def innerAt (ht : h+1 ≤ d) (v : Fin (2^(d-(h+1)))) (i : Fin (2^(h+1))) : Inner d :=
  (⟨d-(h+1), by omega⟩, blockEquiv ht (v,i))

def blockPair (i : Fin (2^(h+1))) (r : Fin 2) : Fin (portWidth h) :=
  ⟨2*i.val + r.val, by
    have ib : i.val < 2^h*2 := by simpa only [pow_succ] using i.isLt
    unfold portWidth
    omega⟩

def innerControl (P : SwapNetwork) (h v : ℕ) (a : Fin (portWidth h)) (k : Fin 3) : Bool :=
  if k.val = 0 then P.lambda h v a
  else if k.val = 1 then P.rho h v a
  else P.tau h v a

def innerMask (P : SwapNetwork) (h v : ℕ) (a : Fin (portWidth h)) (b t : Bool) : Bool :=
  if t then P.up h v b a else P.down h v b a

private noncomputable def innerEntry (h : ℕ) (w : Fin (2^d)) (r : Fin 2)
    (f : ∀ h : ℕ, ℕ → Fin (portWidth h) → Bool) : Bool :=
  if ht : h+1 ≤ d then
    let a := (blockEquiv ht).symm w
    f h a.1.val (blockPair a.2 r)
  else false

private theorem innerHeight (ht : h+1 ≤ d) (v : Fin (2^(d-(h+1)))) (i : Fin (2^(h+1))) :
    d-(innerAt ht v i).1.val-1 = h := by
  change d-(d-(h+1))-1 = h
  omega

def decodedPair (k : Fin 6) : Fin 2 := ⟨k.val/3, by omega⟩
def decodedControl (k : Fin 6) : Fin 3 := ⟨k.val%3, by omega⟩

private theorem decoded_pairKey (r : Fin 2) (k : Fin 3) : decodedPair (pairKey r k) = r :=
  Fin.ext (by change (3*r.val+k.val)/3 = r.val; omega)

private theorem decoded_controlKey (r : Fin 2) (k : Fin 3) : decodedControl (pairKey r k) = k :=
  Fin.ext (by change (3*r.val+k.val)%3 = k.val; omega)

private def leafEntry (P : SwapNetwork) (v : ℕ) (k : Fin 5) : Bool :=
  match k.val with
  | 0 => P.leaf v ⟨1,by decide⟩ ⟨0,by decide⟩
  | 1 => P.leaf v ⟨2,by decide⟩ ⟨0,by decide⟩
  | 2 => P.leaf v ⟨2,by decide⟩ ⟨1,by decide⟩
  | 3 => P.leaf v ⟨3,by decide⟩ ⟨0,by decide⟩
  | _ => P.leaf v ⟨3,by decide⟩ ⟨1,by decide⟩

private theorem leafEntry_key (P : SwapNetwork) (v : ℕ)
    (i : Fin 4) (k : Fin (swapLeafWidth i)) : leafEntry P v (leafKey k) = P.leaf v i k := by
  fin_cases i <;> (fin_cases k <;> rfl)

/-- Write the exact selected program coordinates. Gate indices start at the
first gate block, and empty tail blocks have no program coordinates. -/
noncomputable def write (_big : 2*s < 2^d) (P : SwapNetwork)
    (op : ℕ → Bool → Bool → Bool) (pad flip : Fin s → Bool) : Program s d
  | .inl ((j,w),k) =>
    innerEntry (d-j.val-1) w (decodedPair k) (fun h v a => innerControl P h v a (decodedControl k))
  | .inr (.inl ((j,w),b,r,t)) =>
    innerEntry (d-j.val-1) w r (fun h v a => innerMask P h v a b t)
  | .inr (.inr (.inl (w,k))) =>
    leafEntry P ((blockEquiv (Nat.zero_le d)).symm w).1.val k
  | .inr (.inr (.inr (.inl (i,x,y)))) => op (s+i.val) x y
  | .inr (.inr (.inr (.inr (i,b)))) => if b then flip i else pad i

variable (big : 2*s < 2^d) (P : SwapNetwork)
  (op : ℕ → Bool → Bool → Bool) (pad flip : Fin s → Bool)

theorem write_inner_index (j : Fin d) (w : Fin (2^d)) (k : Fin 6) :
    let h := d-j.val-1
    let a := (blockEquiv (show h+1 ≤ d from by have := j.isLt; omega)).symm w
    write big P op pad flip (.inl ((j,w),k)) =
      innerControl P h a.1.val (blockPair a.2 (decodedPair k)) (decodedControl k) := by
  have ht : d-j.val-1+1 ≤ d := by have := j.isLt; omega
  simp [write, innerEntry, ht]

theorem write_zeroMask
    (up : ∀ h v b i, P.up h v b i = false) (down : ∀ h v b i, P.down h v b i = false)
    (j : Fin d) (w : Fin (2^d)) (b : Bool) (r : Fin 2) (t : Bool) :
    write big P op pad flip (.inr (.inl ((j,w),b,r,t))) = false := by
  cases t <;> simp [write, innerEntry, innerMask, up, down]

@[simp] theorem write_inner (ht : h+1 ≤ d) (v : Fin (2^(d-(h+1)))) (i : Fin (2^(h+1)))
    (r : Fin 2) (k : Fin 3) :
    write big P op pad flip (.inl (innerAt ht v i,pairKey r k)) =
      innerControl P h v.val (blockPair i r) k := by
  change innerEntry (d-(innerAt ht v i).1.val-1) (blockEquiv ht (v,i)) (decodedPair (pairKey r k))
    (fun h v a => innerControl P h v a (decodedControl (pairKey r k))) = _
  rw [innerHeight ht v i, decoded_pairKey, decoded_controlKey]
  simp [innerEntry, ht]

@[simp] theorem write_mask (ht : h+1 ≤ d) (v : Fin (2^(d-(h+1)))) (i : Fin (2^(h+1)))
    (b : Bool) (r : Fin 2) (t : Bool) :
    write big P op pad flip (.inr (.inl (innerAt ht v i,b,r,t))) =
      innerMask P h v.val (blockPair i r) b t := by
  change innerEntry (d-(innerAt ht v i).1.val-1) (blockEquiv ht (v,i)) r
    (fun h v a => innerMask P h v a b t) = _
  rw [innerHeight ht v i]
  simp [innerEntry, ht]

@[simp] theorem write_leaf (v : Fin (2^(d-0))) (i : Fin 4) (k : Fin (swapLeafWidth i)) :
    write big P op pad flip
      (.inr (.inr (.inl (blockEquiv (Nat.zero_le d) (v,0),leafKey k)))) =
      P.leaf v.val i k := by
  change leafEntry P (((blockEquiv (Nat.zero_le d)).symm
    (blockEquiv (Nat.zero_le d) (v,0))).1.val) (leafKey k) = _
  rw [Equiv.symm_apply_apply, leafEntry_key]

@[simp] theorem write_op (i : Fin (s+1)) (x y : Bool) :
    write big P op pad flip (.inr (.inr (.inr (.inl (i,x,y))))) = op (s+i.val) x y :=
  rfl

@[simp] theorem write_pad (i : Fin s) :
    write big P op pad flip (.inr (.inr (.inr (.inr (i,false))))) = pad i :=
  rfl

@[simp] theorem write_flip (i : Fin s) :
    write big P op pad flip (.inr (.inr (.inr (.inr (i,true))))) = flip i :=
  rfl

#print axioms write
#print axioms write_inner_index
#print axioms write_zeroMask
#print axioms write_inner
#print axioms write_mask
#print axioms write_leaf
#print axioms write_op
#print axioms write_pad
#print axioms write_flip

end Andreev.Bit.Compact
