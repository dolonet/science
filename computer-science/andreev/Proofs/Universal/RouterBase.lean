import CompactCompiler
import CompactNumber
import UniversalPlan

namespace Andreev.Bit.Compact

variable {s d h v : ℕ}

def routerInputs (s d : ℕ) := (tapNumber s d).size + s

abbrev RouterWire (s d : ℕ) := PlanWire (routerInputs s d) (NetVertex s d)
abbrev RouterRule (s d k : ℕ) :=
  BitRule (Fin 7) (routerInputs s d) (NetVertex s d) (netKey s d) k

abbrev RouterSetting (s d : ℕ) := Fin (tapNumber s d).size → Bool

def routerProgram (σ : RouterSetting s d) : Program s d :=
  fun i => σ ((tapNumber s d).rank i)

def routerCfg (i : Tap s d) : RouterWire s d :=
  .inl (Fin.castAdd s ((tapNumber s d).rank i))

def routerDatum (i : Fin s) : RouterWire s d :=
  .inl (Fin.natAdd (tapNumber s d).size i)

def routerOff : RouterWire s d := .inr (.inl ())
def routerSrc (a : Lane d) : RouterWire s d := .inr (.inr (.inr (.inl a)))
def routerRet (a : Lane d) : RouterWire s d := .inr (.inr (.inl a))
def routerAcc (i : Fin (s+1)) : RouterWire s d := .inr (.inr (.inr (.inr i)))

@[simp] theorem routerCfg_value (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (i : Tap s d) :
    planValue (Fin.append σ x) z (routerCfg i) = routerProgram σ i := by
  simp [routerCfg, planValue, routerProgram]

@[simp] theorem routerDatum_value (σ : RouterSetting s d) (x : Fin s → Bool)
    (z : NetVertex s d → Bool) (i : Fin s) :
    planValue (Fin.append σ x) z (routerDatum i) = x i := by
  simp [routerDatum, planValue]

@[simp] theorem routerOff_value (y : Fin (routerInputs s d) → Bool) (z : NetVertex s d → Bool) :
    planValue y z routerOff = false := rfl
@[simp] theorem routerSrc_value (y : Fin (routerInputs s d) → Bool) (z : NetVertex s d → Bool)
    (a : Lane d) : planValue y z (routerSrc a) = netS z a := rfl
@[simp] theorem routerRet_value (y : Fin (routerInputs s d) → Bool) (z : NetVertex s d → Bool)
    (a : Lane d) : planValue y z (routerRet a) = netR z a := rfl
@[simp] theorem routerAcc_value (y : Fin (routerInputs s d) → Bool) (z : NetVertex s d → Bool)
    (i : Fin (s+1)) : planValue y z (routerAcc i) = netA z i := rfl

/-- The selected coordinates for a pair are addressed from either of
its two positions in the parent. -/
def routerInner (a : Lane d) (nz : 0 < a.h) : Inner d :=
  (⟨d-a.h, by have := a.level; omega⟩,a.cell.1)

def routerPair (a : Lane d) : Fin 2 := ⟨a.j/2%2,Nat.mod_lt _ (by decide)⟩

def routerControlTap (a : Lane d) (nz : 0 < a.h) (k : Fin 3) : Tap s d :=
  .inl (routerInner a nz,pairKey (routerPair a) k)

def routerMaskTap (a : Lane d) (nz : 0 < a.h) (b t : Bool) : Tap s d :=
  .inr (.inl (routerInner a nz,b,routerPair a,t))

def routerLeafTap (a : Lane d) {i : Fin 4} (k : Fin (swapLeafWidth i)) : Tap s d :=
  .inr (.inr (.inl (a.cell.1,leafKey k)))

def routerGateTap (i : Fin (s+1)) (a b : Bool) : Tap s d :=
  .inr (.inr (.inr (.inl (i,a,b))))

def routerDataTap (i : Fin s) (b : Bool) : Tap s d :=
  .inr (.inr (.inr (.inr (i,b))))

theorem routerInner_at (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (i : Fin (portWidth (h+1))) :
    routerInner (atLane ht vt i) (Nat.zero_lt_succ _) =
      inner ht vt (halfIndex (portWidth_succ h) i) := by
  simp only [routerInner, atLane, Lane.cell, inner, halfIndex,
    show i.val/2/2=i.val/4 by omega]

theorem routerPair_at (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (i : Fin (portWidth (h+1))) :
    routerPair (atLane ht vt i) = pair (halfIndex (portWidth_succ h) i) := rfl

theorem routerLeafTap_at (vt : v < 2^(d-0)) (i : Fin 4) (k : Fin (swapLeafWidth i)) :
    routerLeafTap (d := d) (s := s) (atLane (Nat.zero_le d) vt i) k =
      .inr (.inr (.inl (tip vt,leafKey k))) := by
  have zero : i.val/4 = 0 := Nat.div_eq_of_lt i.isLt
  simp only [routerLeafTap, Lane.cell, atLane, zero]
  rfl

theorem routerChild_at (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (i : Fin (portWidth (h+1))) (b : Bool) :
    (atLane ht vt i).child (Nat.zero_lt_succ _) b =
      atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) (halfIndex (portWidth_succ h) i) :=
  rfl

theorem routerChild_parent (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (i : Fin (portWidth h)) (b c : Bool) :
    (atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i).parent ht c =
      atLane ht vt (swapSource (portWidth_succ h) i c) := by
  have div : portPath v b / 2 = v := by
    cases b
    · simp [portPath, Bool.toNat]
    · simp [portPath, Bool.toNat]
      omega
  apply Lane.ext
  · rfl
  · exact div
  · cases c <;> rfl

theorem routerChild_color (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1)))
    (i : Fin (portWidth h)) (b : Bool) :
    decide ((atLane (Nat.le_of_succ_le ht) (portPath_valid ht vt b) i).v%2 = 1) = b := by
  change decide (portPath v b % 2 = 1) = b
  cases b
  · simp [portPath, Bool.toNat]
  · simp [portPath, Bool.toNat]
    omega

theorem routerMask_read (big : 2*s < 2^d) (p : Program s d)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (i : Fin (portWidth (h+1))) (b t : Bool) :
    p (routerMaskTap (atLane ht vt i) (Nat.zero_lt_succ _) b t) =
      (panel p).invert ht vt b (halfIndex (portWidth_succ h) i) t := by
  rw [panel_mask big, routerMaskTap, routerInner_at, routerPair_at]

theorem routerReturn_read (big : 2*s < 2^d) (p : Program s d)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (i : Fin (portWidth (h+1))) :
    let a := atLane ht vt i
    ((panel p).program s).graph.ret (h+1) v i =
      if i.val%2 = 1 then
        if p (routerControlTap a (Nat.zero_lt_succ _) 2) then 1
        else swapReturnCode (!p (routerControlTap a (Nat.zero_lt_succ _) 1))
      else swapReturnCode (p (routerControlTap a (Nat.zero_lt_succ _) 1)) := by
  have pos : (atLane ht vt i).place.2.val % 2 = i.val % 2 := by
    change i.val%4%2 = i.val%2
    omega
  have pairPos : (⟨(atLane ht vt i).place.2.val/2, by omega⟩ : Fin 2) =
      routerPair (atLane ht vt i) := Fin.ext (by
        change i.val%4/2 = i.val/2%2
        omega)
  simp only [Panel.program,dif_pos (And.intro ht vt)]
  rw [panel_inner big]
  simp only [gateCode, Bool.false_eq_true, if_false, pos, pairPos,
    decide_eq_true_eq, routerControlTap, routerInner_at]

theorem routerSend_read (big : 2*s < 2^d) (p : Program s d)
    (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (i : Fin (portWidth h)) (b : Bool) :
    ((panel p).program s).graph.send h v b i =
      swapSendCode (xor b
        (p (routerControlTap (atLane ht vt (halfLeft (portWidth_succ h) i)) (Nat.zero_lt_succ _) 0))) := by
  have hb : b.toNat ≤ 1 := by cases b <;> decide
  let j : Fin (portWidth (h+1)) := ⟨2*i.val+b.toNat,by rw [portWidth_succ]; omega⟩
  let a := atLane ht vt j
  let left := halfLeft (portWidth_succ h) i
  have pairJ : halfIndex (portWidth_succ h) j = i := Fin.ext (by
    change (2*i.val+b.toNat)/2 = i.val
    omega)
  have pairL : halfIndex (portWidth_succ h) left = i := halfIndex_swapSource _ _ false
  have parity : decide (a.place.2.val % 2 = 1) = b := by
    change decide ((2*i.val+b.toNat)%4%2=1) = b
    cases b
    · exact decide_eq_false (by change ¬ (2*i.val+0)%4%2=1; omega)
    · exact decide_eq_true (by change (2*i.val+1)%4%2=1; omega)
  have pairPlace : (⟨a.place.2.val/2, by omega⟩ : Fin 2) = pair i := Fin.ext (by
    change (2*i.val+b.toNat)%4/2 = i.val%2
    omega)
  simp only [Panel.program, dif_pos (And.intro ht vt)]
  change (panel p).code a true = _
  rw [panel_inner big]
  simp only [gateCode, parity, pairPlace, if_true, pairJ, routerControlTap,
    routerInner_at, routerPair_at, pairL]

#print axioms routerProgram
#print axioms routerInner_at
#print axioms routerMask_read
#print axioms routerReturn_read
#print axioms routerSend_read

end Andreev.Bit.Compact
