import Grid.ClosedCircuitGateNeighbors

/-! Read back the addresses of earlier-layer gates and the two
boundary cases without accessing the circuit's evaluated values. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau
open Graph (Slot)

def leftPos {B : ℕ} (p : Fin B) : Option (Fin B) :=
  if p.val = 0 then none else some ⟨p.val-1,by have := p.isLt; omega⟩

def rightPos {B : ℕ} (p : Fin B) : Option (Fin B) :=
  if h : p.val+1 < B then some ⟨p.val+1,h⟩ else none

theorem band_left {n T : ℕ} (p : Fin (band n T)) :
    movedPosition n T p .left = leftPos p := by
  by_cases h : p.val = 0
  · rw [leftPos,if_pos h]
    cases H : movedPosition n T p .left with
    | none => rfl
    | some j =>
      have he := movedPosition_iff.mp H
      simp only [address,Motion.delta] at he
      omega
  · rw [leftPos,if_neg h]
    apply movedPosition_iff.mpr
    simp only [address,Motion.delta]
    omega

theorem band_right {n T : ℕ} (p : Fin (band n T)) :
    movedPosition n T p .right = rightPos p := by
  by_cases h : p.val+1 < band n T
  · rw [rightPos,dif_pos h]
    apply movedPosition_iff.mpr
    simp [address,Motion.delta]
    omega
  · rw [rightPos,dif_neg h]
    cases H : movedPosition n T p .right with
    | none => rfl
    | some j =>
      have he := movedPosition_iff.mp H
      simp only [address,Motion.delta] at he
      omega

theorem constId_value {S B T : ℕ} (b : Bool) :
    (constId (S:=S) (B:=B) (T:=T) b).val = b.toNat := by cases b <;> rfl

structure ReferenceBank (S B T : ℕ) (t : Fin (T+1)) (v : Values 96) : Prop where
  step : v 25 = t.val
  layer : v 7 = B*(S*slots S)
  point : v 6 = S*slots S
  slots : v 5 = TimeCircuit.slots S

theorem priorAt_value {S B T : ℕ} {t : Fin (T+1)} {v : Values 96} (h : ReferenceBank S B T t v)
    (p : Fin B) (a : Fin S) (j : Slot) (hj : v j = a.val) :
    priorAt v p.val j = (bodyId (previousTime t) p a (lastSlot S)).val := by
  rw [bodyId_value]
  simp only [priorAt,h.step,h.layer,h.point,h.slots,hj,previousTime,lastSlot,slots]
  rw [Nat.add_comm 1,Nat.add_sub_cancel]

theorem left_value {S n T : ℕ} {t : Fin (T+1)} {v : Values 96}
    (h : ReferenceBank S (band n T) T t v) (C : LocalModel S (band n T))
    (p : Fin (band n T)) (a : Fin S) (j : Slot) (hj : v j = a.val)
    (hleft : C.left p = movedPosition n T p .left) :
    (if p.val = 0 then (decide (v j = C.blank.val)).toNat else priorAt v (p.val-1) j) =
      (C.readId (previousTime t) (C.left p) a).val := by
  rw [hleft,band_left,leftPos]
  by_cases hp : p.val = 0
  · simp only [if_pos hp,LocalModel.readId,constId_value,hj]
    apply congrArg Bool.toNat
    rw [Bool.eq_iff_iff]
    simp [Fin.ext_iff,eq_comm]
  · simp only [if_neg hp,LocalModel.readId]
    exact priorAt_value h ⟨p.val-1,by have := p.isLt; omega⟩ a j hj

theorem right_value {S n T : ℕ} {t : Fin (T+1)} {v : Values 96}
    (h : ReferenceBank S (band n T) T t v) (C : LocalModel S (band n T))
    (p : Fin (band n T)) (a : Fin S) (j : Slot) (hj : v j = a.val)
    (hright : C.right p = movedPosition n T p .right) :
    (if p.val+1 = band n T then (decide (v j = C.blank.val)).toNat else priorAt v (p.val+1) j) =
      (C.readId (previousTime t) (C.right p) a).val := by
  rw [hright,band_right,rightPos]
  by_cases hp : p.val+1 = band n T
  · rw [if_pos hp,dif_neg (by omega : ¬p.val+1 < band n T)]
    simp only [LocalModel.readId,constId_value,hj]
    apply congrArg Bool.toNat
    rw [Bool.eq_iff_iff]
    simp [Fin.ext_iff,eq_comm]
  · have H : p.val+1 < band n T := by have := p.isLt; omega
    simp only [hp,if_false,dif_pos H,LocalModel.readId]
    exact priorAt_value h ⟨p.val+1,H⟩ a j hj

end Grid.Closed.Circuit
