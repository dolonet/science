import Grid.CircuitRunEmit

/-! Initial symbols use the same binary subtraction as gate address
arithmetic. The one-way source scan carries its remaining position in
one binary word, and stops immediately at the end of the source. -/
namespace Grid.CircuitRun
open Grid.TimeCircuit Grid.Complexity.CookTableau Grid.CircuitTape

def readAt {w : ℕ} : ℕ → Word w → List Bool → Option Bool
  | _, _, [] => none
  | 0, _, b :: _ => some b
  | k+1, seek, _ :: bits =>
    match seek.sub (Word.ofNat w 1) with
    | none => none
    | some next => readAt k next bits

theorem readAt_correct {w : ℕ} {j : ℕ} (a : Word w) (ha : a.value = j) (bits : List Bool) :
    readAt j a bits = bits.get? j := by
  induction j generalizing a bits with
  | zero => cases bits <;> rfl
  | succ k ih =>
    cases bits with
    | nil => rfl
    | cons b bits =>
      have hw : 1 < 2^w := (by omega : 1 ≤ a.value).trans_lt a.fits
      have h := Word.sub_exact a (Word.ofNat w 1) (by rw [Word.ofNat_value hw]; omega)
      have hk : k < 2^w := (by omega : k ≤ a.value).trans_lt a.fits
      rw [Word.ofNat_value hw, ha] at h
      rw [readAt, h]
      exact ih _ (by rw [Word.ofNat_value (by omega : k+1-1 < 2^w),Nat.add_sub_cancel]) bits

def seekInput (w T p : ℕ) (bits : List Bool) : Option Bool := do
  let addr ← (Word.ofNat w p).sub (Word.ofNat w T)
  readAt addr.value addr bits

theorem seekInput_correct {w T p : ℕ} (bits : List Bool) (hp : p < 2^w) (hT : T < 2^w) :
    seekInput w T p bits = if T ≤ p then readBit bits (p-T) else none := by
  unfold seekInput
  by_cases h : T ≤ p
  · have H := Word.sub_exact (Word.ofNat w p) (Word.ofNat w T)
      (by simpa only [Word.ofNat_value hp,Word.ofNat_value hT] using h)
    rw [H]
    dsimp only [Bind.bind, Option.bind]
    simpa only [Option.some_bind, Word.ofNat_value hp, Word.ofNat_value hT,
      Word.ofNat_value ((Nat.sub_le p T).trans_lt hp), if_pos h, readBit_spec] using
      readAt_correct (Word.ofNat w (p-T)) (Word.ofNat_value ((Nat.sub_le p T).trans_lt hp)) bits
  · have H : (Word.ofNat w p).sub (Word.ofNat w T) = none := by
      dsimp only [Word.sub]
      split
      · rename_i hcarry
        have hv := rippleWord_value (Word.ofNat w p) (Word.ofNat w T).complement true
        dsimp only at hv
        have he : (Word.ofNat w T).complement.value + T + 1 = 2^w := by
          have hc := littleValue_complement (Word.ofNat w T).val
          simpa only [Word.complement, Word.value, (Word.ofNat w T).property,
            show littleValue (Word.ofNat w T).val = T from Word.ofNat_value hT] using hc
        rw [hcarry, Word.ofNat_value hp] at hv
        change (rippleWord (Word.ofNat w p) (Word.ofNat w T).complement true).1.value +
          2^w * 1 = p + (Word.ofNat w T).complement.value + 1 at hv
        omega
      · rfl
    rw [H, if_neg h]
    rfl

variable {q a r : ℕ} {M : Machine q a r}

def Deterministic.wordBandModel (D : Deterministic M) (enc : Bool → Fin a)
    (bits : List Bool) (n T w : ℕ) : LocalModel (alphabetSize q a) (band n T) :=
  { D.rawBandModel enc bits n T with
    initial := fun p => cellIndex q a
      (((seekInput w T p.val bits).map enc).getD M.blank,
        if p.val = T then some M.start else none) }

theorem Deterministic.wordBandModel_spec (D : Deterministic M) (enc : Bool → Fin a)
    (bits : List Bool) (n T w : ℕ) (hB : band n T < 2^w) :
    Deterministic.wordBandModel D enc bits n T w = D.rawBandModel enc bits n T := by
  have ht : T < 2^w := (show T ≤ band n T by unfold band; omega).trans_lt hB
  have hi (p : Fin (band n T)) :
      ((seekInput w T p.val bits).map enc).getD M.blank = initialSymbol M.blank enc bits T p.val := by
    rw [seekInput_correct bits (p.isLt.trans hB) ht, initialSymbol]
    split <;> rfl
  dsimp only [Deterministic.wordBandModel, Grid.TimeCircuit.Deterministic.rawBandModel]
  congr 1
  funext p
  rw [hi]

end Grid.CircuitRun
