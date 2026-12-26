import Grid.CircuitRunGate
import Grid.CircuitRunLoop
import Grid.CircuitRunInput

/-! Composition of the bounded input counter, clock/layout computation,
address decoder, local gates, and binary signed output loop. The sink is
write-only for the generator. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.Complexity.Guard Grid.Complexity.Stream

def fileBits (w : ℕ) (f : File) : WordFile w := fun r => Word.ofNat w (f r)

theorem fileBits_correct (w : ℕ) (f : File) (h : ∀ r, f r < 2^w) :
    unpackFile (fileBits w f) = f := by
  funext r
  exact Word.ofNat_value (h r)

def emitRecord {σ : Type} (put : Put σ) (w : ℕ) (out : σ) (r : Record) : Option σ :=
  putRecordWord put r.1 (fileBits w r.2) out

theorem emitRecord_correct {σ : Type} (put : Put σ) (w : ℕ) (out : σ) (r : Record)
    (h : ∀ a, r.2 a < 2^w) (hs : fitsStack w r) (hw : 1 < 2^w) :
    emitRecord put w out r = some (putRecord put w r out) := by
  have ef := fileBits_correct w r.2 h
  have ht : fitsStack w (r.1, unpackFile (fileBits w r.2)) := by rwa [ef, Prod.eta]
  rw [emitRecord, putRecordWord_spec _ _ _ _ hw ht, ef, Prod.eta]

def emitHeader {σ : Type} (put : Put σ) (w cells : ℕ) (out : σ) : σ :=
  (Word.ofNat w cells).val.reverse.foldl put (put (putOnes put w out) false)

theorem emitHeader_correct {σ : Type} (put : Put σ) (w cells : ℕ) (out : σ) :
    emitHeader put w cells out = putHeader put cells w out := by
  simp [emitHeader, Word.ofNat, putHeader, writeDigits_spec]

def guardRecord (m : ℕ) (j : Fin (m+2)) : Record := (.guard,load m 0 j.val 0 0 0)

def finishRecord {m : ℕ} (p : Bool) (out : Fin m) : Record :=
  (.finish (!p),load m 0 0 out.val 0 0)

def emitGate {σ : Type} {S B T m : ℕ} (put : Put σ) (C : LocalModel S B)
    (w : ℕ) (p : Bool) (hm : m = gateCount S B T) (out : σ) (j : Fin m) : Option σ := do
  let i := Fin.cast hm j
  let addr ← wordAddress w i
  let g ← gateWord C w addr
  emitRecord put w out (gateRecord p i g)

theorem emitGate_correct {σ : Type} {S B T w : ℕ} (put : Put σ) (C : LocalModel S B)
    (p : Bool) (out : σ) (j : Fin (gateCount S B T))
    (hS : 0 < S) (hB : 0 < B) (hcap : gateCount S B T+4 < 2^w)
    (hw : signedWidth (gateCount S B T) ≤ w) :
    emitGate put C w p rfl out j = some (putRecord put w (gateRecord p j ((C.circuit T).gate j)) out) := by
  let R := gateRecord p j ((C.circuit T).gate j)
  have hc := circuit_space p (C.circuit T)
  have hr : R ∈ recordsCircuit p (C.circuit T) := by
    refine List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ ?_))
    exact List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩
  have hf a := (hc.1 R hr a).trans_lt hcap
  have hs : fitsStack w R := by
    intro b hb e he
    obtain ⟨hp,hl⟩ := hc.2.2.2 R hr b hb e he
    exact ⟨hp, hl.trans_le (Nat.pow_le_pow_right (by decide) hw)⟩
  have H := emitRecord_correct put w out R hf hs (by omega)
  simp only [emitGate, Fin.cast_refl, id_eq, Word.ofNat_value, Bind.bind, Option.bind,
    wordAddress_correct j hS hB hcap, gateWord_correct C _ hS hB hcap]
  exact H

def emitCircuit {σ : Type} {S B T : ℕ} (put : Put σ) (C : LocalModel S B)
    (w m : ℕ) (hm : m = gateCount S B T) (hcap : m+4 < 2^w) (p : Bool) (out : σ) : Option σ := do
  let out := emitHeader put w (m+3) out
  let out ← emitRecord put w out (.start,load m 0 0 0 0 0)
  let out ← wholeLoop (fun out j => emitRecord put w out (guardRecord m j))
    (show m+2 < 2^w by omega) out
  let final ← resolve (S := S) (B := B) (T := T) w (.inr (.inr (Fin.last (B*S))))
  let out ← emitRecord put w out (finishRecord p final)
  wholeLoop (emitGate put C w p hm) (show m < 2^w by omega) out

private theorem fold_records {σ : Type} (put : Put σ) (w : ℕ) (l : List Record) (s : σ) :
    l.foldl (fun s r => putRecord put w r s) s = (l.bind (recordBits w)).foldl put s := by
  induction l generalizing s with
  | nil => rfl
  | cons a l ih => rw [List.foldl_cons, List.cons_bind, List.foldl_append, ← putRecord_spec, ih]

private theorem semantic_output {σ : Type} {S B T w : ℕ} (put : Put σ) (C : LocalModel S B)
    (p : Bool) (out : σ) :
    let m := gateCount S B T
    let s := putHeader put (m+3) w out
    let s := putRecord put w (.start, load m 0 0 0 0 0) s
    let s := (List.finRange (m+2)).foldl (fun s j => putRecord put w (guardRecord m j) s) s
    let s := putRecord put w (finishRecord p (C.circuit T).out) s
    (List.finRange m).foldl (fun s j => putRecord put w (gateRecord p j ((C.circuit T).gate j)) s) s =
      (streamBits (m+3) w (recordsCircuit p (C.circuit T))).foldl put out := by
  dsimp only [recordsCircuit, preamble, streamBits, guardRecord, finishRecord]
  simp only [List.append_bind, List.foldl_append, List.cons_bind, putHeader_spec]
  rw [← List.map_coe_finRange]
  simp only [List.map_map, List.foldl_map, Function.comp_apply, LocalModel.circuit, Function.comp_def,
    putRecord_spec]
  rw [← fold_records, ← fold_records]
  simp only [List.foldl_map, Function.comp_def, putRecord_spec]

theorem emitCircuit_correct {σ : Type} {S B T w : ℕ} (put : Put σ) (C : LocalModel S B)
    (p : Bool) (out : σ) (hS : 0 < S) (hB : 0 < B)
    (hcap : gateCount S B T+4 < 2^w) (hw : signedWidth (gateCount S B T) ≤ w) :
    let m := gateCount S B T
    emitCircuit put C w m rfl hcap p out =
      some ((streamBits (m+3) w (recordsCircuit p (C.circuit T))).foldl put out) := by
  let m := gateCount S B T
  have hc := circuit_space p (C.circuit T)
  have emit (s : σ) (r : Record) (hr : r ∈ recordsCircuit p (C.circuit T)) :
      emitRecord put w s r = some (putRecord put w r s) := by
    apply emitRecord_correct
    · exact fun a => (hc.1 r hr a).trans_lt hcap
    · intro block bmem e emem
      obtain ⟨hp,hl⟩ := hc.2.2.2 r hr block bmem e emem
      exact ⟨hp,hl.trans_le (Nat.pow_le_pow_right (by decide) hw)⟩
    · omega
  have hstart : (Tag.start, load m 0 0 0 0 0) ∈ recordsCircuit p (C.circuit T) := by
    rw [recordsCircuit]
    apply List.mem_append.mpr
    left
    exact List.mem_cons_self ..
  have hg (j : Fin (m+2)) : guardRecord m j ∈ recordsCircuit p (C.circuit T) := by
    rw [recordsCircuit]
    refine List.mem_append.mpr (Or.inl (List.mem_cons_of_mem _ ?_))
    exact List.mem_map.mpr ⟨j.val, List.mem_range.mpr j.isLt,rfl⟩
  have hf : finishRecord p (C.circuit T).out ∈ recordsCircuit p (C.circuit T) := by
    rw [recordsCircuit]
    exact List.mem_append.mpr (Or.inr (List.mem_cons_self ..))
  dsimp only [emitCircuit, Bind.bind, Option.bind]
  rw [emit _ _ hstart]
  simp only [emitHeader_correct]
  rw [wholeLoop_spec _ (fun s j => putRecord put w (guardRecord m j) s) _ _ (fun s j => emit s _ (hg j))]
  rw [resolve_correct _ hcap]
  have hfinal : addrIndex S B T (.inr (.inr (Fin.last (B*S)))) = (C.circuit T).out := rfl
  rw [hfinal]
  dsimp only
  rw [emit _ _ hf]
  dsimp only
  rw [wholeLoop_spec _ (fun s j => putRecord put w (gateRecord p j ((C.circuit T).gate j)) s) _ _
    (fun s j => emitGate_correct put C p s j hS hB hcap hw)]
  rw [semantic_output put C p out]

end Grid.CircuitRun
