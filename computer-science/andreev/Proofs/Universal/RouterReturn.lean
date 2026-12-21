import RouterBase

namespace Andreev.Bit.Compact

variable {s d h v : ℕ}

def routerLeafSelectWire (vt : v < 2^(d-0)) (j : Fin 4) (b : Bool) : RouterWire s d :=
  if has : b.toNat < swapLeafWidth j then
    routerCfg (routerLeafTap (atLane (Nat.zero_le d) vt j) ⟨b.toNat,has⟩)
  else routerOff

def routerLeafDataWire (vt : v < 2^(d-0)) (j c : Fin 4) : RouterWire s d :=
  if 1 ≤ c.val ∧ c.val ≤ j.val then
    routerSrc (atLane (Nat.zero_le d) vt ⟨c.val-1,by change c.val-1 < 4; omega⟩)
  else routerOff

def routerLeafWire (vt : v < 2^(d-0)) (j : Fin 4) (k : Fin 7) : RouterWire s d :=
  match k.val with
  | 0 => routerLeafSelectWire vt j false
  | 1 => routerLeafSelectWire vt j true
  | 2 => routerLeafDataWire vt j 1
  | 3 => routerLeafDataWire vt j 2
  | 4 => routerLeafDataWire vt j 3
  | _ => routerOff

def routerLeafTable (b : Fin 7 → Bool) : Bool :=
  if b 1 then (if b 0 then b 4 else b 3) else if b 0 then b 2 else false

private theorem routerLeafSelect_earlier (vt : v < 2^(d-0)) (j : Fin 4) (b : Bool)
    (w : NetVertex s d)
    (eq : routerLeafSelectWire vt j b = .inr (.inr w)) : False := by
  unfold routerLeafSelectWire at eq
  split at eq <;> cases eq

private theorem routerLeafData_earlier (vt : v < 2^(d-0)) (j c : Fin 4)
    (w : NetVertex s d) (eq : routerLeafDataWire vt j c = .inr (.inr w)) :
    netKey s d w < returnKey d 0 j.val := by
  unfold routerLeafDataWire at eq
  split at eq
  · rename_i valid
    cases eq
    apply sourceKey_lt_returnKey_of_lt
    change c.val-1 < j.val
    omega
  · cases eq

def routerLeaf (vt : v < 2^(d-0)) (j : Fin 4) :
    RouterRule s d (returnKey d 0 j.val) where
  wire := routerLeafWire vt j
  table := routerLeafTable
  earlier := by
    intro k w eq
    fin_cases k
    · exact (routerLeafSelect_earlier vt j false w eq).elim
    · exact (routerLeafSelect_earlier vt j true w eq).elim
    · exact routerLeafData_earlier vt j 1 w eq
    · exact routerLeafData_earlier vt j 2 w eq
    · exact routerLeafData_earlier vt j 3 w eq
    · cases eq
    · cases eq

private theorem routerLeafSelect_value (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (vt : v < 2^(d-0)) (j : Fin 4) (b : Bool) :
    planValue (Fin.append σ x) z (routerLeafSelectWire vt j b) =
      swapLeafDigit (fun k : Fin (swapLeafWidth j) =>
        routerProgram σ (.inr (.inr (.inl (tip vt,leafKey k))))) b := by
  unfold routerLeafSelectWire swapLeafDigit
  split
  · rw [routerCfg_value, routerLeafTap_at]
  · rw [routerOff_value]

private theorem routerLeafData_value (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (vt : v < 2^(d-0)) (j c : Fin 4) :
    planValue (Fin.append σ x) z (routerLeafDataWire vt j c) =
      leafBit (fun i => netS z (atLane (Nat.zero_le d) vt i)) j c := by
  unfold routerLeafDataWire leafBit
  split <;> rfl

theorem routerLeaf_run (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (vt : v < 2^(d-0)) (j : Fin 4) :
    (routerLeaf vt j).run (Fin.append σ x) z =
      ((panel (routerProgram σ)).program s).graph.route 0 v
        (fun i => netS z (atLane (Nat.zero_le d) vt i)) j := by
  let p := routerProgram σ
  let f (k : Fin (swapLeafWidth j)) := p (.inr (.inr (.inl (tip vt,leafKey k))))
  have read : ((panel p).program s).graph.ret 0 v j =
      readCode (swapLeafDigit f false) (swapLeafDigit f true) := by
    simp only [Panel.program,dif_pos (And.intro (Nat.zero_le d) vt)]
    exact panel_leaf big p vt j
  rw [PortNetwork.route, read]
  change routerLeafTable (fun k => planValue (Fin.append σ x) z (routerLeafWire vt j k)) = _
  unfold routerLeafTable
  change (if planValue _ _ (routerLeafSelectWire vt j true) then
    if planValue _ _ (routerLeafSelectWire vt j false) then planValue _ _ (routerLeafDataWire vt j 3)
    else planValue _ _ (routerLeafDataWire vt j 2)
    else if planValue _ _ (routerLeafSelectWire vt j false) then planValue _ _ (routerLeafDataWire vt j 1)
    else false) = _
  simp only [routerLeafSelect_value, routerLeafData_value]
  change (if swapLeafDigit f true then
    if swapLeafDigit f false then _ else _ else if swapLeafDigit f false then _ else false) = _
  cases hl : swapLeafDigit f false <;> cases hh : swapLeafDigit f true <;>
    simp [readCode, hl, hh, leafBit]

def routerLocal (a : Lane d) : Lane d :=
  ⟨a.h,a.v,2*(a.j/2),a.level,a.path,by have := a.pos; omega⟩

def routerLocalWire (a : Lane d) : RouterWire s d :=
  if a.j % 2 = 1 then routerSrc (routerLocal a) else routerOff

def routerReturnWire (a : Lane d) (nz : 0 < a.h) (k : Fin 7) : RouterWire s d :=
  match k.val with
  | 0 => routerCfg (routerControlTap a nz 1)
  | 1 => routerCfg (routerControlTap a nz 2)
  | 2 => routerLocalWire a
  | 3 => routerRet (a.child nz false)
  | 4 => routerRet (a.child nz true)
  | 5 => routerCfg (routerMaskTap a nz false true)
  | _ => routerCfg (routerMaskTap a nz true true)

def routerReturnTable (odd : Bool) (b : Fin 7 → Bool) : Bool :=
  if odd && b 1 then b 2
  else if xor odd (b 0) then xor (b 4) (b 6) else xor (b 3) (b 5)

private theorem routerLocal_before (a : Lane d) (w : NetVertex s d)
    (eq : routerLocalWire a = .inr (.inr w)) :
    netKey s d w < returnKey d a.h a.j := by
  unfold routerLocalWire at eq
  split at eq
  · rename_i odd
    cases eq
    apply sourceKey_lt_returnKey_of_lt
    change 2*(a.j/2) < a.j
    omega
  · cases eq

def routerReturn (a : Lane d) (nz : 0 < a.h) :
    RouterRule s d (returnKey d a.h a.j) where
  wire := routerReturnWire a nz
  table := routerReturnTable (decide (a.j%2 = 1))
  earlier := by
    intro k w eq
    fin_cases k
    · cases eq
    · cases eq
    · exact routerLocal_before a w eq
    · cases eq
      exact a.returnKey_child_lt nz false
    · cases eq
      exact a.returnKey_child_lt nz true
    · cases eq
    · cases eq

theorem routerLocal_at (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (j : Fin (portWidth (h+1))) :
    routerLocal (atLane ht vt j) =
      atLane ht vt (halfLeft (portWidth_succ h) (halfIndex (portWidth_succ h) j)) := rfl

theorem routerReturn_run (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (j : Fin (portWidth (h+1))) :
    let a := atLane ht vt j
    let P := (panel (routerProgram σ)).program s
    (routerReturn a (Nat.zero_lt_succ _)).run (Fin.append σ x) z =
      returnBit (portWidth_succ h) (fun i => netS z (atLane ht vt i))
        (fun b i => xor (netR z (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i))
          (P.graph.up h v b i))
        j (P.graph.ret (h+1) v j) := by
  let a := atLane ht vt j
  let nz := Nat.zero_lt_succ h
  let p := routerProgram σ
  let R (k : Fin 3) := p (routerControlTap a nz k)
  dsimp only
  rw [routerReturn_read big p ht vt j]
  change routerReturnTable (decide (j.val%2=1))
    (fun k => planValue (Fin.append σ x) z (routerReturnWire a nz k)) = _
  unfold routerReturnTable
  change (if decide (j.val%2=1) && planValue _ _ (routerCfg (routerControlTap a nz 2))
    then planValue _ _ (routerLocalWire a)
    else if xor (decide (j.val%2=1)) (planValue _ _ (routerCfg (routerControlTap a nz 1)))
    then xor (planValue _ _ (routerRet (a.child nz true)))
      (planValue _ _ (routerCfg (routerMaskTap a nz true true)))
    else xor (planValue _ _ (routerRet (a.child nz false)))
      (planValue _ _ (routerCfg (routerMaskTap a nz false true)))) = _
  have mask (b : Bool) :
      p (routerMaskTap a nz b true) =
        ((panel p).program s).graph.up h v b (halfIndex (portWidth_succ h) j) := by
    simp only [Panel.program,dif_pos (And.intro ht vt)]
    exact routerMask_read big p ht vt j b true
  have cfg (k : Fin 3) : p (routerControlTap a nz k) = R k := rfl
  have child (b : Bool) : a.child nz b =
      atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) (halfIndex (portWidth_succ h) j) :=
    routerChild_at ht vt j b
  dsimp only [p] at mask cfg ⊢
  simp only [routerCfg_value, routerRet_value, mask, child, cfg]
  by_cases odd : j.val%2 = 1
  · have localValue :
        planValue (Fin.append σ x) z (routerLocalWire a) =
          netS z (atLane ht vt (halfLeft (portWidth_succ h) (halfIndex (portWidth_succ h) j))) := by
      unfold routerLocalWire
      rw [if_pos (show a.j%2 = 1 from odd), routerSrc_value, routerLocal_at]
    rw [localValue]
    cases htau : R 2 <;> cases hrho : R 1 <;> simp
      [returnBit, swapReturnCode, odd, htau, hrho,
        show (3 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide, show (3 : Fin 4) ≠ 2 by decide]
  · cases hrho : R 1 <;> simp [returnBit,swapReturnCode,odd,hrho,show (3 : Fin 4) ≠ 2 by decide]

#print axioms routerLeaf
#print axioms routerLeaf_run
#print axioms routerReturn
#print axioms routerReturn_run

end Andreev.Bit.Compact
