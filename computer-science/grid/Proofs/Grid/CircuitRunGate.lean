import Grid.CircuitRunIndex

/-! Locally generated gates for the bounded runner. The transition table,
symbol triples, and slot tags are fixed with the source machine. Dynamic
gate references go through the checked binary address packer. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.Guard

def readIdWord {S B T : ℕ} (C : LocalModel S B) (w : ℕ)
    (t : Fin (T+1)) (p : Option (Fin B)) (a : Fin S) : Option (Fin (gateCount S B T)) :=
  match p with
  | none => some (constId (decide (C.blank = a)))
  | some p => resolve w (.inr (.inl (t,p,a,lastSlot S)))

theorem readIdWord_correct {S B T w : ℕ} (C : LocalModel S B)
    (t : Fin (T+1)) (p : Option (Fin B)) (a : Fin S)
    (h : gateCount S B T+4 < 2^w) :
    readIdWord C w t p a = some (C.readId t p a) := by
  cases p with
  | none => rfl
  | some p =>
    change resolve w (.inr (.inl (t,p,a,lastSlot S))) = some (bodyId t p a (lastSlot S))
    exact resolve_correct _ h

def localGateWord {S B T : ℕ} (C : LocalModel S B) (w : ℕ)
    (t : Fin (T+1)) (p : Fin B) (a : Fin S) (j : Fin (triples S)) (f : Fin 3) :
    Option (Gate (gateCount S B T)) :=
  let v := (tripleIndex S).symm j
  if f.val = 0 then do
    let x ← readIdWord C w (previousTime t) (C.left p) v.1
    let y ← readIdWord C w (previousTime t) (some p) v.2.1
    some (.both x y)
  else if f.val = 1 then
    if C.update v.1 v.2.1 v.2.2 = a then do
      let x ← resolve w (.inr (.inl (t,p,a,branchSlot j 0)))
      let y ← readIdWord C w (previousTime t) (C.right p) v.2.2
      some (.both x y)
    else some (.const false)
  else do
    let x ← resolve w (.inr (.inl (t,p,a,prevSlot j)))
    let y ← resolve w (.inr (.inl (t,p,a,branchSlot j 1)))
    some (.either x y)

theorem localGateWord_correct {S B T w : ℕ} (C : LocalModel S B)
    (t : Fin (T+1)) (p : Fin B) (a : Fin S) (j : Fin (triples S)) (f : Fin 3)
    (h : gateCount S B T+4 < 2^w) :
    localGateWord C w t p a j f = some (localGate C t p a j f) := by
  unfold localGateWord localGate
  dsimp only
  split
  · simp [readIdWord_correct _ _ _ _ h]
  · split
    · split
      · simp [readIdWord_correct _ _ _ _ h, resolve_correct _ h, bodyId]
      · rfl
    · simp [resolve_correct _ h, bodyId]

def bodyGateWord {S B T : ℕ} (C : LocalModel S B) (w : ℕ) (t : Fin (T+1)) (p : Fin B)
    (a : Fin S) (k : Fin (slots S)) : Option (Gate (gateCount S B T)) :=
  if t.val = 0 then some (.const (decide (C.initial p = a))) else
  match (slotIndex S).symm k with
  | .inl _ => some (.const false)
  | .inr (j,f) => localGateWord C w t p a j f

theorem bodyGateWord_correct {S B T w : ℕ} (C : LocalModel S B)
    (t : Fin (T+1)) (p : Fin B) (a : Fin S) (k : Fin (slots S))
    (h : gateCount S B T+4 < 2^w) :
    bodyGateWord C w t p a k = some (bodyGate C t p a k) := by
  by_cases ht : t.val = 0
  · simp [bodyGateWord,bodyGate,ht]
  · cases hk : (slotIndex S).symm k with
    | inl z => simp [bodyGateWord,bodyGate,ht,hk]
    | inr jf =>
      obtain ⟨j,f⟩ := jf
      simp [bodyGateWord,bodyGate,ht,hk,localGateWord_correct _ _ _ _ _ _ h]

def finalGateWord {S B : ℕ} (C : LocalModel S B) (w T : ℕ) (j : Fin (B*S+1)) :
    Option (Gate (gateCount S B T)) :=
  if h : j.val = 0 then some (.const false)
  else do
    let i : Fin (B*S) := ⟨j.val-1, by have := j.isLt; omega⟩
    let p ← wordSplit w i
    let old : Fin (B*S+1) := ⟨i.val, i.isLt.trans (Nat.lt_succ_self _)⟩
    let x ← resolve w (.inr (.inr old))
    let y ← if C.accepting p.2 then resolve w (.inr (.inl (Fin.last T,p.1,p.2,lastSlot S)))
      else some (constId false)
    some (.either x y)

theorem finalGateWord_correct {S B T w : ℕ} (C : LocalModel S B)
    (j : Fin (B*S+1)) (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    finalGateWord C w T j = some (finalGate C T j) := by
  have H (x : ℕ) (hx : x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
        B*(S*slots S), bodySize S B T, gateCount S B T, gateCount S B T+2,
        gateCount S B T+3, gateCount S B T+4]) := (layout_words hS hB x hx).trans_lt h
  unfold finalGateWord finalGate
  split
  · rfl
  · dsimp only
    rw [wordSplit_correct _ (Fin.isLt _ |>.trans (H (B*S) (by simp))) (H S (by simp))]
    simp only [Bind.bind, Option.bind, resolve_correct _ h, outId]
    split <;> simp [resolve_correct _ h, bodyId]

def gateWord {S B T : ℕ} (C : LocalModel S B) (w : ℕ) :
    Address S B T → Option (Gate (gateCount S B T))
  | .inl b => some (.const b)
  | .inr (.inl (t,p,a,k)) => bodyGateWord C w t p a k
  | .inr (.inr j) => finalGateWord C w T j

theorem gateWord_correct {S B T w : ℕ} (C : LocalModel S B) (a : Address S B T)
    (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    gateWord C w a = some (nodeGate C a) := by
  rcases a with b | ⟨t,p,a,k⟩ | j
  · rfl
  · exact bodyGateWord_correct C t p a k h
  · exact finalGateWord_correct C j hS hB h

end Grid.CircuitRun
