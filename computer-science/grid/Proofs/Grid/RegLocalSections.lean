import Grid.RegLocalWords

/-! Section selection and final-reference formation use the layout's
actual body-size word. These are the two operations previously using
a natural second section offset and implicit finite-sum selection. -/
namespace Grid.RegLocal.Circuit
open Grid.TimeCircuit Grid.CircuitRun

def cut {u v w : ℕ} (limit : Word w) (i : Fin (u+v)) : Option (Fin u ⊕ Fin v) := do
  let a := word w i.val
  if limit.le a then
    let r ← a.sub limit
    (indexOfWord v r).map Sum.inr
  else
    (indexOfWord u a).map Sum.inl

theorem cut_exact {u v w : ℕ} (limit : Word w) (hlim : limit.value = u)
    (i : Fin (u+v)) (hi : i.val < 2^w) :
    cut limit i = some (finSumFinEquiv.symm i) := by
  by_cases h : i.val < u
  · have hl : ¬ limit.le (Word.ofNat w i.val) = true := by
      rw [Word.le_spec,hlim,Word.ofNat_value hi]
      omega
    let j : Fin u := ⟨i.val,h⟩
    have H : i = Fin.castAdd v j := Fin.ext rfl
    have hj : j.val = i.val := rfl
    have he := indexOfWord_correct (w := w) j (hj.symm ▸ hi)
    change indexOfWord u (Word.ofNat w i.val) = some j at he
    simp only [cut,word_eq]
    rw [if_neg hl,he,H,finSumFinEquiv_symm_apply_castAdd]
    rfl
  · have hu : u ≤ i.val := by omega
    have hk : i.val-u < v := by have := i.isLt; omega
    let j : Fin v := ⟨i.val-u,hk⟩
    have hm : j.val < 2^w := (Nat.sub_le ..).trans_lt hi
    have H : i = Fin.natAdd u j := Fin.ext (by change i.val = u+(i.val-u); omega)
    have hl : limit.le (Word.ofNat w i.val) = true := by
      rw [Word.le_spec,hlim,Word.ofNat_value hi]
      exact hu
    have he := Word.sub_exact (Word.ofNat w i.val) limit (by
      rwa [Word.ofNat_value hi,hlim])
    simp only [cut,word_eq]
    rw [if_pos hl,he,Word.ofNat_value hi,hlim]
    dsimp only [Bind.bind,Option.bind]
    rw [indexOfWord_correct (w := w) j hm,H,finSumFinEquiv_symm_apply_natAdd]
    rfl

def sectionAddress {S B T w : ℕ} (body : Word w) (i : Fin (gateCount S B T)) :
    Option (Address S B T) := do
  let a ← cut (u := 2) (word w 2) i
  match a with
  | .inl b => some (.inl (finTwoEquiv b))
  | .inr rest =>
    let b ← cut (u := bodySize S B T) body rest
    match b with
    | .inl j => (wordBody w j).map (fun c => .inr (.inl c))
    | .inr j => some (.inr (.inr j))

theorem sectionAddress_exact {S B T w : ℕ} (body : Word w) (hb : body.value = bodySize S B T)
    (i : Fin (gateCount S B T)) (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    sectionAddress body i = some ((addrIndex S B T).symm i) := by
  have hi := i.isLt.trans ((Nat.le_add_right ..).trans_lt h)
  have hw : 2 < 2^w := by omega
  rw [← splitAddress_spec i]
  simp only [sectionAddress,splitAddress,word_eq,cut_exact _ (Word.ofNat_value hw) i hi,
    Bind.bind,Option.bind]
  cases (finSumFinEquiv : Fin 2 ⊕ Fin _ ≃ _).symm i with
  | inl b => rfl
  | inr j =>
    have hj := j.isLt.trans ((Nat.le_add_left _ 2).trans_lt
      ((Nat.le_add_right (gateCount S B T) 4).trans_lt h))
    dsimp only
    rw [cut_exact _ hb j hj]
    cases he : (finSumFinEquiv : Fin (bodySize S B T) ⊕ Fin _ ≃ _).symm j with
    | inl k => simp only [he,wordBody_correct _ hS hB h,splitBody_spec]; rfl
    | inr k => rfl

def finalReference {S B T w : ℕ} (body : Word w) (j : Fin (B*S+1)) :
    Option (Fin (gateCount S B T)) := do
  let base ← (word w 2).add body
  let a ← base.add (word w j.val)
  indexOfWord _ a

theorem finalReference_exact {S B T w : ℕ} (body : Word w) (hb : body.value = bodySize S B T)
    (j : Fin (B*S+1)) (h : gateCount S B T+4 < 2^w) :
    finalReference (S := S) (B := B) (T := T) body j = some (outId j) := by
  have hj : (outId (T := T) j).val < 2^w :=
    (outId (T := T) j).isLt.trans ((Nat.le_add_right ..).trans_lt h)
  have he : 2+bodySize S B T+j.val = (outId (T := T) j).val := by
    change 2+bodySize S B T+j.val = 2+(bodySize S B T+j.val)
    omega
  have hbase : 2+bodySize S B T < 2^w := (Nat.le_add_right _ _).trans_lt (he.symm ▸ hj)
  have H := congrArg (Word.ofNat w) hb
  rw [Word.ofNat_back] at H
  simp only [finalReference,word_eq]
  rw [H,add_ofNat hbase]
  change ((Word.ofNat w (2+bodySize S B T)).add (Word.ofNat w j.val)).bind _ = _
  rw [add_ofNat (he.symm ▸ hj),Option.some_bind,he,indexOfWord_correct _ hj]

end Grid.RegLocal.Circuit
