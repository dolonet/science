import RouterBase

namespace Andreev.Bit.Compact

variable {s d h v : ℕ}

def routerSendWire (a : Lane d) (lt : a.h < d) (k : Fin 7) : RouterWire s d :=
  let parent := a.parent lt false
  let nz := Nat.zero_lt_succ a.h
  match k.val with
  | 0 => routerCfg (routerControlTap parent nz 0)
  | 1 => routerSrc parent
  | 2 => routerSrc (a.parent lt true)
  | 3 => routerCfg (routerMaskTap parent nz (decide (a.v%2 = 1)) false)
  | _ => routerOff

def routerSendTable (b : Bool) (x : Fin 7 → Bool) : Bool :=
  xor (if xor b (x 0) then x 2 else x 1) (x 3)

def routerSend (a : Lane d) (lt : a.h < d) : RouterRule s d (sourceKey d a.h a.j) where
  wire := routerSendWire a lt
  table := routerSendTable (decide (a.v%2 = 1))
  earlier := by
    intro k w eq
    fin_cases k
    · cases eq
    · cases eq
      exact a.sourceKey_parent_lt lt false
    · cases eq
      exact a.sourceKey_parent_lt lt true
    · cases eq
    · cases eq
    · cases eq
    · cases eq

theorem routerSend_run (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (i : Fin (portWidth h)) :
    let a := atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i
    (routerSend a ht).run (Fin.append σ x) z =
      ((panel (routerProgram σ)).program s).graph.toChild h v
        (fun j => netS z (atLane ht vt j)) b i := by
  let a := atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i
  let left := halfLeft (portWidth_succ h) i
  let p := routerProgram σ
  have P₀ : a.parent ht false = atLane ht vt left := routerChild_parent ht vt i b false
  have P₁ : a.parent ht true = atLane ht vt (halfRight (portWidth_succ h) i) :=
    routerChild_parent ht vt i b true
  have color := routerChild_color ht vt i b
  have loc : halfIndex (portWidth_succ h) left = i := halfIndex_swapSource _ _ false
  have mask : p (routerMaskTap (atLane ht vt left) (Nat.zero_lt_succ _) b false) =
      ((panel p).program s).graph.down h v b i := by
    simp only [Panel.program,dif_pos (And.intro ht vt)]
    rw [routerMask_read big p ht vt left b false, loc]
  dsimp only
  rw [PortNetwork.toChild, routerSend_read big p ht vt i b]
  change routerSendTable (decide (a.v%2=1))
    (fun k => planValue (Fin.append σ x) z (routerSendWire a ht k)) = _
  unfold routerSendTable
  change xor
    (if xor (decide (a.v%2=1)) (planValue _ _ (routerCfg (routerControlTap (a.parent ht false)
      (Nat.zero_lt_succ _) 0))) then planValue _ _ (routerSrc (a.parent ht true))
      else planValue _ _ (routerSrc (a.parent ht false)))
    (planValue _ _ (routerCfg (routerMaskTap (a.parent ht false) (Nat.zero_lt_succ _)
      (decide (a.v%2=1)) false))) = _
  dsimp only [p] at mask ⊢
  simp only [color, P₀, P₁, routerCfg_value, routerSrc_value, mask]
  cases hs : xor b (p (routerControlTap (atLane ht vt left) (Nat.zero_lt_succ _) 0)) <;>
    simp only [hs, Bool.false_eq_true, if_false, if_true, swapSendCode, Bool.true_eq,
      sendBit, show (2 : Fin 4) ≠ 1 by decide, not_false_eq_true]

theorem routerRootBlock (j : Fin (portWidth d)) : j.val/4 < 2^d := by
  have := j.isLt
  unfold portWidth at this
  omega

def routerGateWire (j : Fin (portWidth d)) (active : s ≤ j.val/4 ∧ j.val/4 ≤ 2*s)
    (output : j.val%4 = 2) (k : Fin 7) : RouterWire s d :=
  if hk : k.val < 2 then
    routerRet (Lane.root ⟨4*(j.val/4)+k.val,by omega⟩)
  else if k.val < 6 then
    routerCfg (routerGateTap ⟨j.val/4-s,by have := active.2; omega⟩
      (decide (4 ≤ k.val)) (decide (k.val%2 = 1)))
  else routerOff

def routerRootWire (j : Fin (portWidth d)) (k : Fin 7) : RouterWire s d :=
  if data : j.val/4 < s then
    if j.val%4 = 0 then
      match k.val with
      | 0 => routerDatum ⟨j.val/4,data⟩
      | 1 => routerCfg (routerDataTap ⟨j.val/4,data⟩ true)
      | _ => routerOff
    else routerOff
  else if j.val%4 < 2 then
    if k.val = 0 then routerRet (Lane.root j) else routerOff
  else if ho : j.val%4 = 2 then
    if active : s ≤ j.val/4 ∧ j.val/4 ≤ 2*s then routerGateWire j active ho k
    else routerOff
  else routerOff

def routerOpIndex (a b : Bool) : Fin 7 :=
  if a then (if b then 5 else 4) else (if b then 3 else 2)

def routerRootTable (s : ℕ) (j : Fin (portWidth d)) (b : Fin 7 → Bool) : Bool :=
  if j.val/4 < s then xor (b 0) (b 1)
  else if j.val%4 = 2 then b (routerOpIndex (b 0) (b 1))
  else b 0

private theorem routerRoot_before {i j : Fin (portWidth d)} (h : i.val ≤ j.val) :
    netKey s d (.inl (Lane.root i)) < sourceKey d d j.val := by
  change returnKey d d i.val < sourceKey d d j.val
  refine (returnKey_lt_sourceKey d d i.val le_rfl).trans_le ?_
  simp only [sourceKey, Nat.sub_self, pow_zero, Nat.one_mul, Nat.add_zero]
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right h 1)

private theorem routerGate_earlier (j : Fin (portWidth d)) (active : s ≤ j.val/4 ∧ j.val/4 ≤ 2*s)
    (output : j.val%4 = 2) (k : Fin 7) (w : NetVertex s d)
    (eq : routerGateWire j active output k = .inr (.inr w)) :
    netKey s d w < sourceKey d d j.val := by
  unfold routerGateWire at eq
  split at eq
  · cases eq
    apply routerRoot_before
    change 4*(j.val/4)+k.val ≤ j.val
    omega
  · split at eq <;> cases eq

private theorem routerRoot_earlier (j : Fin (portWidth d)) (k : Fin 7) (w : NetVertex s d)
    (eq : routerRootWire j k = .inr (.inr w)) : netKey s d w < sourceKey d d j.val := by
  unfold routerRootWire at eq
  split at eq
  · split at eq
    · fin_cases k <;> cases eq
    · cases eq
  · split at eq
    · split at eq
      · cases eq
        exact routerRoot_before le_rfl
      · cases eq
    · split at eq
      · split at eq
        · exact routerGate_earlier j (by assumption) (by assumption) k w eq
        · cases eq
      · cases eq

def routerRoot (j : Fin (portWidth d)) : RouterRule s d (sourceKey d d j.val) where
  wire := routerRootWire j
  table := routerRootTable s j
  earlier := routerRoot_earlier j

private theorem routerGate_value (big : 2*s < 2^d) (σ : RouterSetting s d)
    (x : Fin s → Bool) (z : NetVertex s d → Bool) (j : Fin (portWidth d))
    (active : s ≤ j.val/4 ∧ j.val/4 ≤ 2*s) (output : j.val%4 = 2) (a b : Bool) :
    planValue (Fin.append σ x) z (routerGateWire j active output (routerOpIndex a b)) =
      ((panel (routerProgram σ)).program s).op (j.val/4) a b := by
  let i : Fin (s+1) := ⟨j.val/4-s,by have := active.2; omega⟩
  have index : j.val/4 = s+i.val := by dsimp [i]; have := active.1; omega
  conv_rhs => rw [index, panel_gate big]
  cases a <;> cases b <;> exact routerCfg_value σ x z _

theorem routerRoot_run (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (j : Fin (portWidth d)) :
    let P := (panel (routerProgram σ)).program s
    (routerRoot j).run (Fin.append σ x) z =
      rootSource (P.read x) P.op (fun i => netR z (Lane.root i)) j := by
  dsimp only
  unfold BitRule.run routerRoot routerRootTable rootSource
  by_cases hd : j.val/4 < s
  · by_cases h0 : j.val%4 = 0
    · simp [hd, h0, routerRootWire, RootProgram.read, routerDataTap, panel_flip big]
    · simp [hd, h0, routerRootWire]
  · by_cases ha : j.val%4 < 2
    · have hnot : j.val%4 ≠ 2 := by omega
      simp only [if_neg hd, if_neg hnot, dif_neg hd, if_pos ha, routerRootWire,
        if_pos (show (0 : Fin 7).val = 0 from rfl), routerRet_value]
    · by_cases ho : j.val%4 = 2
      · by_cases active : s ≤ j.val/4 ∧ j.val/4 ≤ 2*s
        · simp only [if_neg hd, if_pos ho, dif_neg hd, if_neg ha, dif_pos ho, dif_pos active,
            routerRootWire]
          rw [routerGate_value big]
          rfl
        · have beyond : 2*s < j.val/4 := by omega
          simp only [if_neg hd, if_pos ho, dif_neg hd, if_neg ha, dif_pos ho, dif_neg active,
            routerRootWire, routerOff_value]
          exact (panel_tail big _ beyond (routerRootBlock j) _ _).symm
      · simp [hd, ha, ho, routerRootWire]

def routerSource (a : Lane d) : RouterRule s d (sourceKey d a.h a.j) :=
  if lt : a.h < d then routerSend a lt
  else
    { wire := (routerRoot a.top).wire
      table := (routerRoot (s := s) a.top).table
      earlier := by
        have eq : a.h = d := Nat.le_antisymm a.level (Nat.le_of_not_gt lt)
        rw [eq]
        exact (routerRoot a.top).earlier }

theorem routerSource_top (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (j : Fin (portWidth d)) :
    let P := (panel (routerProgram σ)).program s
    (routerSource (Lane.root j)).run (Fin.append σ x) z =
      rootSource (P.read x) P.op (fun i => netR z (Lane.root i)) j := by
  dsimp only
  rw [routerSource, dif_neg (show ¬ (Lane.root j).h < d from Nat.lt_irrefl d)]
  exact routerRoot_run big σ x z j

theorem routerSource_below (big : 2*s < 2^d) (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (b : Bool) (i : Fin (portWidth h)) :
    let a := atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i
    (routerSource a).run (Fin.append σ x) z =
      ((panel (routerProgram σ)).program s).graph.toChild h v
        (fun j => netS z (atLane ht vt j)) b i := by
  dsimp only
  rw [routerSource, dif_pos (show (atLane (Nat.le_of_succ_le ht)
    (portPath_valid ht vt b) i).h < d from ht)]
  exact routerSend_run big σ x z ht vt b i

#print axioms routerSend_run
#print axioms routerRoot_run
#print axioms routerSource_top
#print axioms routerSource_below

end Andreev.Bit.Compact
