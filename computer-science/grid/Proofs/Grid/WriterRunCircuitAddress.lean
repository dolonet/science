import Grid.WriterRunCircuitSetup
import Grid.WriterRunAttach
import Grid.RegLocalSections

/-! Decode a circuit label on the word ALU. Both section cuts use the
computed boundary, and each dynamic radix is a checked word product. -/
namespace Grid.WriterRun.Circuit
open Grid.TimeCircuit Grid.CircuitRun Program

private theorem done_value {w : ℕ} {α : Type} (a : α) :
    (Program.done (w:=w) a).value = a := rfl

def splitProgram {u v w : ℕ} (a : Fin (u*v)) (radix : Word w) : Program w (Option (Fin u × Fin v)) :=
  bindOption (ALU.div (RegLocal.word w a.val) radix) (fun (q,r) =>
    atomic (bank [q,r]) (fun _ => if h : q.value < u ∧ r.value < v then some (⟨q.value,h.1⟩,⟨r.value,h.2⟩) else none))

theorem splitProgram_value {u v w : ℕ} (a : Fin (u*v)) (radix : Word w) (h : radix.value = v) :
    (splitProgram a radix).value = wordSplit w a := by
  have he : radix = Word.ofNat w v := by rw [← h,Word.ofNat_back]
  simp only [splitProgram,wordSplit,value_bindOption,ALU.div_value,RegLocal.word_eq,he,Bind.bind,value_atomic]

theorem splitProgram_within {u v w : ℕ} (a : Fin (u*v)) (radix : Word w) :
    Within (splitProgram a radix) (8*w+1) := by
  apply bindOption_within (ALU.div_within _ _)
  intro x _
  obtain ⟨q,r⟩ := x
  apply widen (atomic_within _ _)
  simp
  omega

def bodyAddress {S B T : ℕ} (w : ℕ) (i : Fin (bodySize S B T)) : Program w (Option (Body S B T)) :=
  let s := RegLocal.word w S
  let k := RegLocal.word w (slots S)
  let b := RegLocal.word w B
  bindOption (save [k,b,RegLocal.word w i.val] (ALU.mul s k)) (fun sk =>
    bindOption (save [sk,k,RegLocal.word w i.val] (ALU.mul b sk)) (fun bsk =>
      bindOption (save [sk,k] (splitProgram (u:=T+1) (v:=B*(S*slots S)) i bsk)) (fun (x,rest) =>
        bindOption (save [RegLocal.word w x.val,k] (splitProgram (u:=B) (v:=S*slots S) rest sk)) (fun (y,rest) =>
          bindOption (save [RegLocal.word w x.val,RegLocal.word w y.val]
            (splitProgram (u:=S) (v:=slots S) rest k)) (fun (a,k) => .done (some (x,y,a,k)))))))

theorem bodyAddress_value {S B T w : ℕ} (i : Fin (bodySize S B T))
    (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    (bodyAddress w i).value = wordBody w i := by
  have hu (x : ℕ) (hx : x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
        B*(S*slots S), bodySize S B T, gateCount S B T, gateCount S B T+2,
        gateCount S B T+3, gateCount S B T+4]) : x < 2^w := (layout_words hS hB x hx).trans_lt h
  have he₁ := mul_ofNat (hu S (by simp)) (hu (slots S) (by simp)) (hu (S*slots S) (by simp))
  have he₂ := mul_ofNat (hu B (by simp)) (hu (S*slots S) (by simp)) (hu (B*(S*slots S)) (by simp))
  simp only [bodyAddress,value_bindOption,value_save,ALU.mul_value,RegLocal.word_eq,he₁,he₂,
    Option.some_bind,splitProgram_value _ _ (Word.ofNat_value (hu (B*(S*slots S)) (by simp))),
    splitProgram_value _ _ (Word.ofNat_value (hu (S*slots S) (by simp))),
    splitProgram_value _ _ (Word.ofNat_value (hu (slots S) (by simp))),wordBody,Bind.bind,done_value]

theorem bodyAddress_within {S B T w : ℕ} (i : Fin (bodySize S B T)) :
    Within (bodyAddress w i) (10*w+1) := by
  unfold bodyAddress
  apply bindOption_within (widen (save_within _ (ALU.mul_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro sk _
  apply bindOption_within (widen (save_within _ (ALU.mul_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro bsk _
  apply bindOption_within (widen (save_within _ (splitProgram_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro a _
  obtain ⟨_,_⟩ := a
  apply bindOption_within (widen (save_within _ (splitProgram_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro b _
  obtain ⟨_,_⟩ := b
  apply bindOption_within (widen (save_within _ (splitProgram_within _ _)) (by
    simp only [List.length_cons,List.length_nil]
    omega))
  intro c _
  obtain ⟨_,_⟩ := c
  exact widen (done_within _) (Nat.zero_le _)

def cutProgram {u v w : ℕ} (limit : Word w) (i : Fin (u+v)) : Program w (Option (Fin u ⊕ Fin v)) :=
  let a := RegLocal.word w i.val
  (ALU.le limit a).thenDo (fun large => if large then
    bindOption (ALU.sub a limit) (fun r => atomic (bank [r]) (fun _ => (indexOfWord v r).map Sum.inr))
    else atomic (bank [a]) (fun _ => (indexOfWord u a).map Sum.inl))

theorem cutProgram_value {u v w : ℕ} (limit : Word w) (i : Fin (u+v)) :
    (cutProgram limit i).value = RegLocal.Circuit.cut limit i := by
  simp only [cutProgram,value_then,ALU.le_value,RegLocal.Circuit.cut]
  split
  · simp only [value_bindOption,ALU.sub_value,value_atomic,Bind.bind]
  · rfl

theorem cutProgram_within {u v w : ℕ} (limit : Word w) (i : Fin (u+v)) :
    Within (cutProgram limit i) (3*w+1) := by
  apply then_within
  · exact widen (ALU.le_within _ _) (by omega)
  · split
    · apply bindOption_within (ALU.sub_within _ _)
      intro r _
      apply widen (atomic_within _ _)
      simp
      omega
    · apply widen (atomic_within _ _)
      simp
      omega

def addressProgram {S B T w : ℕ} (body : Word w) (i : Fin (gateCount S B T)) :
    Program w (Option (Address S B T)) :=
  bindOption (save [body] (cutProgram (u:=2) (RegLocal.word w 2) i)) (fun a =>
    match a with
    | .inl b => .done (some (.inl (finTwoEquiv b)))
    | .inr rest => bindOption (cutProgram (u:=bodySize S B T) body rest) (fun b =>
      match b with
      | .inl j => (bodyAddress w j).thenDo (fun u => .done (u.map (fun v => .inr (.inl v))))
      | .inr j => .done (some (.inr (.inr j)))))

theorem addressProgram_value {S B T w : ℕ} (body : Word w) (i : Fin (gateCount S B T))
    (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    (addressProgram body i).value = RegLocal.Circuit.sectionAddress body i := by
  simp only [addressProgram,RegLocal.Circuit.sectionAddress,value_bindOption,value_save,cutProgram_value,Bind.bind]
  apply Option.bind_congr
  intro a _
  rcases a with b | j
  · rfl
  · simp only [value_bindOption,cutProgram_value]
    apply Option.bind_congr
    intro b _
    rcases b with b | b
    · simp only [value_then,bodyAddress_value _ hS hB h,done_value]
    · rfl

theorem addressProgram_within {S B T w : ℕ} (body : Word w) (i : Fin (gateCount S B T)) :
    Within (addressProgram body i) (10*w+1) := by
  apply bindOption_within
  · apply widen (save_within [body] (cutProgram_within _ _))
    simp
    omega
  · intro a _
    rcases a with b | j
    · exact widen (done_within _) (Nat.zero_le _)
    · apply bindOption_within
      · exact widen (cutProgram_within _ _) (by omega)
      · intro b _
        rcases b with b | b
        · apply then_within (bodyAddress_within _)
          exact widen (done_within _) (Nat.zero_le _)
        · exact widen (done_within _) (Nat.zero_le _)

end Grid.WriterRun.Circuit
