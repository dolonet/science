import Grid.ClosedCircuitGateDecode

/-! Physical body addresses and mixed-radix identities used by the
three local gate branches. No whole circuit is materialized. -/
namespace Grid.Closed.Circuit
open Register Code Macro TimeCircuit Complexity.CookTableau
open Graph (Slot Assign)

abbrev addrNum (v : Values 96) (t p a f : Slot) :=
  v t*v 7 + v p*v 6 + v a*v 5 + v f + 2

def addressWords (d t p a f : Slot) : List GateWord :=
  [.arithmetic (.times d t 7),.arithmetic (.times 46 p 6),.arithmetic (.plus d 46),
    .arithmetic (.times 46 a 5),.arithmetic (.plus d 46),.arithmetic (.plus d f),
    .arithmetic (.up d),.arithmetic (.up d)]

def SafeAddress (d t p a f : Slot) : Prop :=
  (∀ j ∈ [d,t,p,a,f,5,6,7,46], j ∉ scratch) ∧
  d ∉ [p,a,f,5,6,46] ∧ (46 : Slot) ∉ [a,f,5]

theorem address_eval (x : List Bool) (w : ℕ) (hw : 0 < w) (v : Values 96)
    (hv : Fits v w) (hf : v 92 < 2) (d t p a f : Slot) (h : SafeAddress d t p a f)
    (ha : addrNum v t p a f < 2^w) :
    ∃ z, Fits z w ∧ z 92 < 2 ∧ z d = addrNum v t p a f ∧
      (∀ j, j ∉ scratch → j ≠ d → j ≠ 46 → z j = v j) ∧
      Changes (bodyAddress d t p a f) (.start x) w v [] z := by
  obtain ⟨hl,hd,h46⟩ := h
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at hd h46
  obtain ⟨hdp,hda,hdf,hd5,hd6,hd46⟩ := hd
  obtain ⟨h46a,h46f,h465⟩ := h46
  have saf (j : Slot) (h : j = d ∨ j = t ∨ j = p ∨ j = a ∨ j = f ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 46) :
      j ∉ scratch := hl j (by simpa using h)
  have hf' : GateWord.fits w (addressWords d t p a f) v := by
    have sd := saf d (by simp)
    have st := saf t (by simp)
    have sp := saf p (by simp)
    have sa := saf a (by simp)
    have sf := saf f (by simp)
    simp at sd st sp sa sf
    let X := v t*v 7
    let Y := v p*v 6
    let Z := v a*v 5
    have ult : X+Y+Z+v f+2 < 2^w := ha
    have h₀ : X+Y+Z+v f+1 < 2^w := (Nat.le_succ _).trans_lt ult
    have h₁ : X+Y+Z+v f < 2^w := (Nat.le_succ _).trans_lt h₀
    have h₂ : X+Y+Z < 2^w := (Nat.le_add_right ..).trans_lt h₁
    have h₃ : X+Y < 2^w := (Nat.le_add_right ..).trans_lt h₂
    have h₄ : Z < 2^w := (Nat.le_add_left ..).trans_lt h₂
    have h₅ : Y < 2^w := (Nat.le_add_left ..).trans_lt h₃
    have h₆ : X < 2^w := (Nat.le_add_right ..).trans_lt h₃
    change v t*v 7 < 2^w at h₆
    change v p*v 6 < 2^w at h₅
    change v a*v 5 < 2^w at h₄
    dsimp only [X,Y,Z] at h₀ h₁ h₂ h₃ ult
    simp [addressWords,GateWord.fits,GateWord.legal,GateWord.distinct,GateWord.addresses,
      GateWord.bound,GateWord.model,Assign.model,Assign.target,Assign.value,Assign.addresses,
      Function.update,hdp,hda,hdf,hd5,hd6,hd46,h46a,h46f,h465,Ne.symm hdp,Ne.symm hda,Ne.symm hdf,
      Ne.symm hd5,Ne.symm hd6,Ne.symm hd46,Ne.symm h46a,Ne.symm h46f,Ne.symm h465,
      sd,st,sp,sa,sf,h₀,h₁,h₂,h₃,h₄,h₅,h₆,ult]
  obtain ⟨z,hz,hzF,hzM,hzE⟩ := GateWord.execute (.start x) w hw (addressWords d t p a f) v v hv hf
    (fun _ _ => rfl) hf'
  refine ⟨z,hz,hzF,?_,fun j hj h₁ h₂ => ?_,hzE⟩
  · rw [hzM d (saf _ (Or.inl rfl))]
    simp [addressWords,GateWord.models,GateWord.model,Assign.model,Assign.target,Assign.value,
      Function.update,hdp,hda,hdf,hd5,hd6,hd46,h46a,h46f,h465,Ne.symm hdp,Ne.symm hda,Ne.symm hdf,
      Ne.symm hd5,Ne.symm hd6,Ne.symm hd46,Ne.symm h46a,Ne.symm h46f,Ne.symm h465,addrNum]
  · rw [hzM j hj]
    exact GateWord.models_keep _ _ _ (by simp [addressWords,GateWord.targets,Assign.target,h₁,h₂])

theorem bodyId_value {S B T : ℕ} (t : Fin (T+1)) (p : Fin B) (a : Fin S) (k : Fin (slots S)) :
    (bodyId t p a k).val = t.val*(B*(S*slots S))+p.val*(S*slots S)+a.val*slots S+k.val+2 := by
  change 2+(k.val+slots S*a.val+(S*slots S)*p.val+(B*(S*slots S))*t.val) = _
  simp [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc,Nat.mul_comm]

theorem outId_value {S B T : ℕ} (j : Fin (B*S+1)) :
    (outId (T:=T) j).val = bodySize S B T+2+j.val := by
  change 2+(bodySize S B T+j.val) = _
  omega

theorem branchSlot_value {S : ℕ} (j : Fin (triples S)) (f : Fin 3) :
    (branchSlot j f).val = 1+3*j.val+f.val := by
  change 1+(f.val+3*j.val) = _
  omega

theorem prevSlot_value {S : ℕ} (j : Fin (triples S)) : (prevSlot j).val = 3*j.val := by
  unfold prevSlot
  split
  · rename_i h; change 0 = 3*j.val; omega
  · rw [branchSlot_value]
    change 1+3*(j.val-1)+2 = 3*j.val
    omega

private theorem product_split {A B : ℕ} (a : Fin A) (b : Fin B) :
    (finProdFinEquiv (a,b)).val/B = a.val ∧ (finProdFinEquiv (a,b)).val%B = b.val := by
  have h := (finProdFinEquiv : Fin A × Fin B ≃ Fin (A*B)).symm_apply_apply (a,b)
  exact ⟨congrArg (fun p : Fin A × Fin B => p.1.val) h,congrArg (fun p : Fin A × Fin B => p.2.val) h⟩

theorem decode_bodyId {S B T : ℕ} (t : Fin (T+1)) (p : Fin B) (a : Fin S) (k : Fin (slots S)) :
    let i := (bodyId t p a k).val-2
    let j := i%(B*(S*slots S))
    let r := j%(S*slots S)
    i/(B*(S*slots S)) = t.val ∧ j/(S*slots S) = p.val ∧ r/slots S = a.val ∧ r%slots S = k.val := by
  let r := finProdFinEquiv (a,k)
  let j := finProdFinEquiv (p,r)
  let i := finProdFinEquiv (t,j)
  have he : (bodyId t p a k).val-2 = i.val := by
    change 2+i.val-2 = i.val
    omega
  have hi := product_split t j
  have hj := product_split p r
  have hr := product_split a k
  dsimp only
  rw [he,hi.1,hi.2,hj.1,hj.2,hr.1,hr.2]
  simp

theorem decode_branchSlot {S : ℕ} (j : Fin (triples S)) (f : Fin 3) :
    ((branchSlot j f).val-1)/3 = j.val ∧ ((branchSlot j f).val-1)%3 = f.val := by
  have e : (branchSlot j f).val-1 = (finProdFinEquiv (j,f)).val := by
    change 1+(finProdFinEquiv (j,f)).val-1 = _
    omega
  rw [e]
  exact product_split _ _

theorem decode_tripleIndex {S : ℕ} (a b c : Fin S) :
    let i := (tripleIndex S (a,b,c)).val
    let j := i%(S*S)
    i/(S*S) = a.val ∧ j/S = b.val ∧ j%S = c.val := by
  let j := finProdFinEquiv (b,c)
  have h := product_split a j
  have h' := product_split b c
  change (finProdFinEquiv (a,j)).val/(S*S) = a.val ∧
    ((finProdFinEquiv (a,j)).val%(S*S))/S = b.val ∧ ((finProdFinEquiv (a,j)).val%(S*S))%S = c.val
  rw [h.1,h.2,h'.1,h'.2]
  simp

end Grid.Closed.Circuit
