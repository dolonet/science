import Grid.CircuitRunLayout

/-! Address decoders use the checked binary quotient/remainder loop.
The layout parameters are the radices already computed in registers. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit

def wordSplit {u v : ℕ} (w : ℕ) (i : Fin (u*v)) : Option (Fin u × Fin v) := do
  let (q,r) ← (Word.ofNat w i.val).divMod (Word.ofNat w v)
  if h : q.value < u ∧ r.value < v then
    some (⟨q.value,h.1⟩,⟨r.value,h.2⟩)
  else
    none

theorem wordSplit_correct {u v w : ℕ} (i : Fin (u*v))
    (hi : i.val < 2^w) (hv : v < 2^w) :
    wordSplit w i = some ((finProdFinEquiv : Fin u × Fin v ≃ _).symm i) := by
  have hp : 0 < v := by
    by_contra h
    have H : v = 0 := by omega
    have hi' := i.isLt
    simp [H] at hi'
  have H := Word.divMod_exact (Word.ofNat w i.val) (Word.ofNat w v)
    (show 0 < (Word.ofNat w v).value by rw [Word.ofNat_value hv]; exact hp)
  have hq : i.val/v < 2^w := (Nat.div_le_self ..).trans_lt hi
  have hr : i.val%v < 2^w := (Nat.mod_lt _ hp).trans hv
  simp only [wordSplit, Bind.bind, Option.bind, H, Word.ofNat_value hi, Word.ofNat_value hv,
    Word.ofNat_value hq, Word.ofNat_value hr]
  have h : i.val/v < u ∧ i.val%v < v := ⟨i.divNat.isLt,i.modNat.isLt⟩
  rw [dif_pos h]
  rfl

def wordBody {S B T : ℕ} (w : ℕ) (i : Fin (bodySize S B T)) : Option (Body S B T) := do
  let (t,rest) ← wordSplit w i
  let (p,rest) ← wordSplit w rest
  let (a,k) ← wordSplit w rest
  some (t,p,a,k)

theorem wordBody_correct {S B T w : ℕ} (i : Fin (bodySize S B T))
    (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    wordBody w i = some ((bodyIndex S B T).symm i) := by
  have hu (x : ℕ) (hx : x ∈ [S, B, T, T+1, B*S, B*S+1, slots S, S*slots S,
        B*(S*slots S), bodySize S B T, gateCount S B T, gateCount S B T+2,
        gateCount S B T+3, gateCount S B T+4]) : x < 2^w :=
    (layout_words hS hB x hx).trans_lt h
  have hi := i.isLt.trans (hu (bodySize S B T) (by simp))
  have hR := hu (B*(S*slots S)) (by simp)
  have hS' := hu (S*slots S) (by simp)
  have hK := hu (slots S) (by simp)
  let a := (finProdFinEquiv : Fin (T+1) × Fin (B*(S*slots S)) ≃ _).symm i
  let b := (finProdFinEquiv : Fin B × Fin (S*slots S) ≃ _).symm a.2
  have H₁ : wordSplit w i = some a := wordSplit_correct i hi hR
  have H₂ := wordSplit_correct (w := w) a.2 (a.2.isLt.trans hR) hS'
  have H₃ := wordSplit_correct (w := w) b.2 (b.2.isLt.trans hS') hK
  change (wordSplit w i).bind (fun a =>
    (wordSplit w a.2).bind (fun b =>
      (wordSplit w b.2).bind (fun c => some (a.1,b.1,c.1,c.2)))) = _
  rw [H₁, Option.some_bind, H₂, Option.some_bind]
  change ((wordSplit w b.2).bind _) = _
  rw [H₃, Option.some_bind]
  rfl

def wordAddress {S B T : ℕ} (w : ℕ) (i : Fin (gateCount S B T)) : Option (Address S B T) :=
  match (finSumFinEquiv : Fin 2 ⊕ Fin _ ≃ _).symm i with
  | .inl b => some (.inl (finTwoEquiv b))
  | .inr j =>
    match (finSumFinEquiv : Fin (bodySize S B T) ⊕ Fin _ ≃ _).symm j with
    | .inl p => (wordBody w p).map (fun b => .inr (.inl b))
    | .inr p => some (.inr (.inr p))

theorem wordAddress_correct {S B T w : ℕ} (i : Fin (gateCount S B T))
    (hS : 0 < S) (hB : 0 < B) (h : gateCount S B T+4 < 2^w) :
    wordAddress w i = some ((addrIndex S B T).symm i) := by
  rw [← splitAddress_spec i]
  unfold wordAddress splitAddress
  cases (finSumFinEquiv : Fin 2 ⊕ Fin _ ≃ _).symm i with
  | inl b => rfl
  | inr j =>
    cases h₂ : (finSumFinEquiv : Fin (bodySize S B T) ⊕ Fin _ ≃ _).symm j with
    | inl p =>
      simp only [h₂, wordBody_correct _ hS hB h, splitBody_spec]
      rfl
    | inr p => simp only [h₂]

end Grid.CircuitRun
