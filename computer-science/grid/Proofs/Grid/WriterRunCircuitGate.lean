import Grid.WriterRunCircuitAddress
import Grid.WriterRunCircuitRefs

/-! Evaluate the circuit's local gate definition with bounded address
arithmetic, preserving one predecessor reference across the next call.
The initial-cell reader is passed in explicitly and later instantiated
by the same read-only head walk as the graph writer. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Grid.Complexity.Guard Program

private def combine {m w : ℕ} (a b : Program w (Option (Fin m))) (f : Fin m → Fin m → Gate m) :
    Program w (Option (Gate m)) :=
  bindOption a (fun x => bindOption (save [RegLocal.word w x.val] b) (fun y => .done (some (f x y))))

@[simp] private theorem combine_value {m w : ℕ} (a b : Program w (Option (Fin m))) (f : Fin m → Fin m → Gate m) :
    (combine a b f).value = a.value.bind (fun x => b.value.bind (fun y => some (f x y))) := by
  simp only [combine,value_bindOption,value_save]
  rfl

private theorem combine_within {m w k : ℕ} (a b : Program w (Option (Fin m))) (f : Fin m → Fin m → Gate m)
    (ha : Within a k) (hb : Within b k) : Within (combine a b f) (w+k) := by
  apply bindOption_within (widen ha (Nat.le_add_left _ _))
  intro x _
  apply bindOption_within
  · simpa using save_within [RegLocal.word w x.val] hb
  · exact fun _ _ => widen (done_within _) (Nat.zero_le _)

def readReference {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (t : Fin (T+1)) (p : Option (Fin B)) (a : Fin S) : Program w (Option (Fin (gateCount S B T))) :=
  match p with
  | none => .done (some (constId (decide (C.blank = a))))
  | some p => resolveProgram body (.inr (.inl (t,p,a,lastSlot S)))

theorem readReference_value {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (t : Fin (T+1)) (p : Option (Fin B)) (a : Fin S)
    (hb : body.value = bodySize S B T) (hc : gateCount S B T+4 < 2^w) :
    (readReference C body t p a).value = readIdWord C w t p a := by
  cases p with
  | none => rfl
  | some p => exact resolveProgram_value body (.inr (.inl (t,p,a,lastSlot S))) hb hc

theorem readReference_within {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (t : Fin (T+1)) (p : Option (Fin B)) (a : Fin S) : Within (readReference C body t p a) (8*w+1) := by
  cases p with
  | none => exact widen (done_within _) (Nat.zero_le _)
  | some p => exact resolveProgram_within body (.inr (.inl (t,p,a,lastSlot S)))

def localGateProgram {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (t : Fin (T+1)) (p : Fin B) (a : Fin S) (j : Fin (triples S)) (f : Fin 3) :
    Program w (Option (Gate (gateCount S B T))) :=
  let v := (tripleIndex S).symm j
  if f.val = 0 then combine
    (readReference C body (previousTime t) (C.left p) v.1)
    (readReference C body (previousTime t) (some p) v.2.1) Gate.both
  else if f.val = 1 then
    if C.update v.1 v.2.1 v.2.2 = a then combine
      (resolveProgram body (.inr (.inl (t,p,a,branchSlot j 0))))
      (readReference C body (previousTime t) (C.right p) v.2.2) Gate.both
    else .done (some (.const false))
  else combine (resolveProgram body (.inr (.inl (t,p,a,prevSlot j))))
    (resolveProgram body (.inr (.inl (t,p,a,branchSlot j 1)))) Gate.either

theorem localGateProgram_value {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (t : Fin (T+1)) (p : Fin B) (a : Fin S) (j : Fin (triples S)) (f : Fin 3)
    (hb : body.value = bodySize S B T) (hc : gateCount S B T+4 < 2^w) :
    (localGateProgram C body t p a j f).value = localGateWord C w t p a j f := by
  unfold localGateProgram localGateWord
  dsimp only
  split
  · simp only [combine_value,readReference_value _ _ _ _ _ hb hc,Bind.bind]
  · split
    · split
      · simp only [combine_value,resolveProgram_value _ _ hb hc,readReference_value _ _ _ _ _ hb hc,Bind.bind]
      · rfl
    · simp only [combine_value,resolveProgram_value _ _ hb hc,Bind.bind]

theorem localGateProgram_within {S B T w : ℕ} (C : LocalModel S B) (body : Word w)
    (t : Fin (T+1)) (p : Fin B) (a : Fin S) (j : Fin (triples S)) (f : Fin 3) :
    Within (localGateProgram C body t p a j f) (9*w+1) := by
  unfold localGateProgram
  dsimp only
  split
  · exact widen (combine_within _ _ _ (readReference_within _ _ _ _ _) (readReference_within _ _ _ _ _)) (by omega)
  · split
    · split
      · exact widen (combine_within _ _ _ (resolveProgram_within _ _) (readReference_within _ _ _ _ _)) (by omega)
      · exact widen (done_within _) (Nat.zero_le _)
    · exact widen (combine_within _ _ _ (resolveProgram_within _ _) (resolveProgram_within _ _)) (by omega)

def finalGateProgram {S B T w : ℕ} (C : LocalModel S B) (body : Word w) (j : Fin (B*S+1)) :
    Program w (Option (Gate (gateCount S B T))) :=
  if j.val = 0 then .done (some (.const false)) else
    bindOption (ALU.sub (RegLocal.word w j.val) (RegLocal.word w 1)) (fun j₀ =>
      bindOption (atomic (bank [j₀]) (fun _ => indexOfWord (B*S) j₀)) (fun i =>
        bindOption (save [j₀] (splitProgram i (RegLocal.word w S))) (fun (p,a) =>
          let old : Fin (B*S+1) := ⟨i.val,i.isLt.trans (Nat.lt_succ_self _)⟩
          combine (finalProgram body old)
            (if C.accepting a then resolveProgram body (.inr (.inl (Fin.last T,p,a,lastSlot S)))
             else .done (some (constId false))) Gate.either)))

theorem finalGateProgram_value {S B T w : ℕ} (C : LocalModel S B) (body : Word w) (j : Fin (B*S+1))
    (hb : body.value = bodySize S B T) (hS : 0 < S) (hB : 0 < B) (hc : gateCount S B T+4 < 2^w) :
    (finalGateProgram (T:=T) C body j).value = RegLocal.Circuit.finalGate (T:=T) C body j := by
  have hw : S < 2^w := (layout_words hS hB S (by simp)).trans_lt hc
  unfold finalGateProgram RegLocal.Circuit.finalGate
  split
  · rfl
  · simp only [value_bindOption,value_save,value_atomic,ALU.sub_value,splitProgram_value _ _ (RegLocal.word_value hw),
      combine_value,finalProgram_value,Bind.bind]
    apply Option.bind_congr
    intro j₀ _
    apply Option.bind_congr
    intro i _
    apply Option.bind_congr
    intro ab _
    obtain ⟨p,a⟩ := ab
    apply Option.bind_congr
    intro g _
    split
    · rw [resolveProgram_value _ _ hb hc]
    · rfl

theorem finalGateProgram_within {S B T w : ℕ} (C : LocalModel S B) (body : Word w) (j : Fin (B*S+1)) :
    Within (finalGateProgram (T:=T) C body j) (9*w+1) := by
  unfold finalGateProgram
  split
  · exact widen (done_within _) (Nat.zero_le _)
  · apply bindOption_within (widen (ALU.sub_within _ _) (by omega))
    intro j₀ _
    apply bindOption_within
    · apply widen (atomic_within _ _)
      simp
      omega
    · intro i _
      apply bindOption_within
      · apply widen (save_within [j₀] (splitProgram_within i (RegLocal.word w S)))
        simp
        omega
      · intro p _
        obtain ⟨p,a⟩ := p
        apply widen (combine_within _ _ _ (k:=8*w+1) (widen (finalProgram_within body _) (by omega)) ?_)
        · omega
        · split
          · exact resolveProgram_within body _
          · exact widen (done_within _) (Nat.zero_le _)

def gateProgram {S B T w : ℕ} (C : LocalModel S B) (body : Word w) (init : Fin B → Program w (Fin S)) :
    Address S B T → Program w (Option (Gate (gateCount S B T)))
  | .inl b => .done (some (.const b))
  | .inr (.inl (t,p,a,k)) =>
    if t.val = 0 then (save [RegLocal.word w a.val] (init p)).thenDo (fun s => .done (some (.const (decide (s = a)))))
    else match (slotIndex S).symm k with
      | .inl _ => .done (some (.const false))
      | .inr (j,f) => save [RegLocal.word w t.val,RegLocal.word w p.val,RegLocal.word w a.val]
        (localGateProgram C body t p a j f)
  | .inr (.inr j) => finalGateProgram C body j

theorem gateProgram_value {S B T w : ℕ} (C : LocalModel S B) (body : Word w) (init : Fin B → Program w (Fin S))
    (addr : Address S B T) (hi : ∀ p, (init p).value = C.initial p)
    (hb : body.value = bodySize S B T) (hS : 0 < S) (hB : 0 < B) (hc : gateCount S B T+4 < 2^w) :
    (gateProgram C body init addr).value = RegLocal.Circuit.gate C body addr := by
  rcases addr with b | ⟨t,p,a,k⟩ | j
  · rfl
  · simp only [gateProgram,RegLocal.Circuit.gate,bodyGateWord]
    split
    · rw [value_then,value_save,hi]
      rfl
    · rcases (slotIndex S).symm k with b | ⟨j,f⟩
      · rfl
      · simp only [value_save,localGateProgram_value _ _ _ _ _ _ _ hb hc]
  · exact finalGateProgram_value (T:=T) C body j hb hS hB hc

theorem gateProgram_within {S B T w : ℕ} (C : LocalModel S B) (body : Word w) (init : Fin B → Program w (Fin S))
    (addr : Address S B T) (hi : ∀ p, Within (init p) (8*w+3)) :
    Within (gateProgram C body init addr) (12*w+3) := by
  rcases addr with b | ⟨t,p,a,k⟩ | j
  · exact widen (done_within _) (Nat.zero_le _)
  · simp only [gateProgram]
    split
    · apply then_within
      · apply widen (save_within [_] (hi p))
        simp
        omega
      · exact widen (done_within _) (Nat.zero_le _)
    · rcases (slotIndex S).symm k with b | ⟨j,f⟩
      · exact widen (done_within _) (Nat.zero_le _)
      · apply widen (save_within _ (localGateProgram_within C body t p a j f))
        simp
        omega
  · exact widen (finalGateProgram_within (T:=T) C body j) (by omega)

end Grid.WriterRun.Circuit
