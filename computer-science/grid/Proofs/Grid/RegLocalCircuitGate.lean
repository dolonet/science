import Grid.RegLocalSections

/-! Locally generated gates use the section word already live at the
caller. The previous final-gate address is obtained by a checked
decrement, then assembled with the same section word as the decoder. -/
namespace Grid.RegLocal.Circuit
open Grid.TimeCircuit Grid.CircuitRun Grid.Complexity.Guard Grid.Complexity.Stream

def finalGate {S B T w : ℕ} (C : LocalModel S B) (body : Word w) (j : Fin (B*S+1)) :
    Option (Gate (gateCount S B T)) :=
  if j.val = 0 then some (.const false)
  else do
    let j₀ ← (word w j.val).sub (word w 1)
    let i ← indexOfWord (B*S) j₀
    let p ← wordSplit w i
    let old : Fin (B*S+1) := ⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩
    let x ← finalReference (S := S) (B := B) (T := T) body old
    let y ← if C.accepting p.2 then resolve w (.inr (.inl (Fin.last T,p.1,p.2,lastSlot S)))
      else some (constId false)
    some (.either x y)

theorem finalGate_exact {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (hb : body.value = bodySize S B T) (j : Fin (B*S+1)) (hS : 0 < S) (hB : 0 < B)
    (h : gateCount S B T+4 < 2^w) :
    finalGate C body j = some (Grid.TimeCircuit.finalGate C T j) := by
  have H (x : ℕ) (hx : x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
        B*(S*slots S), bodySize S B T, gateCount S B T, gateCount S B T+2,
        gateCount S B T+3, gateCount S B T+4]) := (layout_words hS hB x hx).trans_lt h
  have hj : j.val < 2^w := j.isLt.trans (H (B*S+1) (by simp))
  have hone : 1 < 2^w := by omega
  unfold finalGate Grid.TimeCircuit.finalGate
  split
  · rfl
  · rename_i hzero
    let i : Fin (B*S) := ⟨j.val-1,by have := j.isLt; omega⟩
    have Hsub := Word.sub_exact (Word.ofNat w j.val) (Word.ofNat w 1) (by
      rw [Word.ofNat_value hj,Word.ofNat_value hone]
      omega)
    rw [Word.ofNat_value hj,Word.ofNat_value hone] at Hsub
    simp only [Bind.bind,Option.bind,word_eq]
    rw [Hsub]
    dsimp only
    have hi := (Nat.sub_le j.val 1).trans_lt hj
    rw [indexOfWord_correct (w := w) i hi]
    dsimp only
    rw [wordSplit_correct _ (i.isLt.trans (H (B*S) (by simp))) (H S (by simp))]
    simp only [finalReference_exact _ hb _ h,resolve_correct _ h,Bind.bind,Option.bind]
    split <;> simp [resolve_correct _ h,bodyId]

def gate {S B T w : ℕ} (C : LocalModel S B) (body : Word w) :
    Address S B T → Option (Gate (gateCount S B T))
  | .inl b => some (.const b)
  | .inr (.inl (t,p,a,k)) => bodyGateWord C w t p a k
  | .inr (.inr j) => finalGate C body j

theorem gate_exact {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (hb : body.value = bodySize S B T) (a : Address S B T) (hS : 0 < S) (hB : 0 < B)
    (h : gateCount S B T+4 < 2^w) :
    gate C body a = some (nodeGate C a) := by
  rcases a with b | ⟨t,p,a,k⟩ | j
  · rfl
  · exact bodyGateWord_correct C t p a k h
  · exact finalGate_exact C body hb j hS hB h

def emitGate {σ : Type} {S B T w m : ℕ} (put : Put σ) (C : LocalModel S B)
    (body : Word w) (p : Bool) (hm : m = gateCount S B T) (out : σ) (j : Fin m) : Option σ := do
  let i := Fin.cast hm j
  let addr ← sectionAddress body i
  let g ← gate C body addr
  putRecordBits put w out (gateRecord p i g)

theorem emitGate_value {σ : Type} {S B T w m : ℕ} (put : Put σ) (C : LocalModel S B)
    (body : Word w) (hb : body.value = bodySize S B T) (p : Bool) (hm : m = gateCount S B T)
    (out : σ) (j : Fin m) (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    emitGate put C body p hm out j = Grid.CircuitRun.emitGate put C w p hm out j := by
  simp only [emitGate,Grid.CircuitRun.emitGate,sectionAddress_exact _ hb _ hS hB h,
    gate_exact _ _ hb _ hS hB h,wordAddress_correct _ hS hB h,gateWord_correct _ _ hS hB h,
    Bind.bind,Option.bind,putRecordBits_eq]

def emitCircuit {σ : Type} {S B T w : ℕ} (put : Put σ) (C : LocalModel S B)
    (body : Word w) (m : ℕ) (hm : m = gateCount S B T) (hcap : m+4 < 2^w)
    (p : Bool) (out : σ) : Option σ := do
  let out := RegLocal.putHeader put w (m+3) out
  let out ← putRecordBits put w out (.start,load m 0 0 0 0 0)
  let out ← wholeLoop (fun out j => putRecordBits put w out (guardRecord m j))
    (show m+2 < 2^w by omega) out
  let final ← finalReference (S := S) (B := B) (T := T) body (Fin.last (B*S))
  let out ← putRecordBits put w out (finishRecord p final)
  wholeLoop (emitGate put C body p hm) (show m < 2^w by omega) out

theorem emitCircuit_value {σ : Type} {S B T w : ℕ} (put : Put σ) (C : LocalModel S B)
    (body : Word w) (hb : body.value = bodySize S B T) (m : ℕ) (hm : m = gateCount S B T)
    (h : m+4 < 2^w) (p : Bool) (out : σ) (hS : 0 < S) (hB : 0 < B) :
    emitCircuit put C body m hm h p out = Grid.CircuitRun.emitCircuit put C w m hm h p out := by
  subst m
  have hg : emitGate put C body p rfl = Grid.CircuitRun.emitGate put C w p rfl := by
    funext out j
    exact emitGate_value put C body hb p rfl out j hS hB h
  simp only [emitCircuit,Grid.CircuitRun.emitCircuit,hg,finalReference_exact _ hb _ h,
    resolve_correct _ h,putRecordBits_eq,RegLocal.putHeader_value,emitHeader_correct]
  rfl

end Grid.RegLocal.Circuit
