import Grid.GraphRunLayout

/-! The configuration decoder performs three fixed-width divisions.
A work cell can be read by descending only to its digit, without
materializing a tape or a list of the preceding digits. -/
namespace Grid.LogGraph.Run
open Tape
variable {states alphabet : ℕ}

private theorem right_radix_pos {u v : ℕ} (a : Fin (u*v)) : 0 < v := by
  by_contra h
  have he : v = 0 := by omega
  have ha := a.isLt
  simp [he] at ha

def split {w u v : ℕ} (hw : 0 < w) (base : Exact w v) (a : Fin (u*v))
    (ha : a.val < 2^w) : Fin u × Fin v :=
  let b := divMod hw ⟨a.val,ha⟩ base.val (by rw [base.property]; exact right_radix_pos a)
  (⟨b.1.val,by
    simp only [b,divMod_quot,base.property]
    exact (finProdFinEquiv.symm a).1.isLt⟩,
   ⟨b.2.val,by
    simp only [b,divMod_rem,base.property]
    exact Nat.mod_lt _ (right_radix_pos a)⟩)

theorem split_correct {w u v : ℕ} (hw : 0 < w) (base : Exact w v) (a : Fin (u*v))
    (ha : a.val < 2^w) : split hw base a ha = finProdFinEquiv.symm a := by
  apply Prod.ext <;> apply Fin.ext <;> simp only [split,divMod_quot,divMod_rem,base.property] <;> rfl

def unpack (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (configCount M n)) : Raw M n :=
  let hw := width_pos M n
  let a := split (u:=states) hw L.inputRadix i (i.isLt.trans (radix_fit M n).2.2)
  let b := split hw L.workRadix a.2 (a.2.isLt.trans (radix_fit M n).2.1)
  let c := split hw L.tapeRadix b.2 (b.2.isLt.trans (radix_fit M n).1)
  (a.1,b.1,c.1,c.2)

theorem unpack_correct (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (configCount M n)) : unpack M n L i = (rawEquiv M n).symm i := by
  simp only [unpack,split_correct]
  rfl

def node (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (vertexCount M n)) : Option (Raw M n) :=
  Fin.cases none (some ∘ unpack M n L) i

theorem node_correct (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (i : Fin (vertexCount M n)) : node M n L i = decodeRaw M n i := by
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change some (unpack M n L i) = some ((rawEquiv M n).symm i)
    rw [unpack_correct]

def cellDigit {w alphabet : ℕ} (hw : 0 < w) (a : Exact w alphabet) :
    (l : ℕ) → l < 2^w → (∀ j ≤ l, alphabet^j < 2^w) →
    Fin (alphabet^l) → Fin l → Fin alphabet
  | 0, _, _, _, i => Fin.elim0 i
  | l+1, hl, h, t, i =>
    let base := exactPower a hw l (h l (Nat.le_succ _)) ((Nat.lt_succ_self _).trans hl)
    let p : Fin alphabet × Fin (alphabet^l) :=
      split hw base (finCongr (pow_succ' alphabet l) t) (t.isLt.trans (h _ le_rfl))
    Fin.cases p.1 (cellDigit hw a l ((Nat.lt_succ_self _).trans hl) (fun j hj => h j (hj.trans (Nat.le_succ _))) p.2) i

theorem cellDigit_correct {w alphabet : ℕ} (hw : 0 < w) (a : Exact w alphabet)
    (l : ℕ) (hl : l < 2^w) (h : ∀ j ≤ l, alphabet^j < 2^w) (t : Fin (alphabet^l)) (i : Fin l) :
    cellDigit hw a l hl h t i = readDigit alphabet l t i := by
  induction l with
  | zero => exact Fin.elim0 i
  | succ l ih =>
    cases i using Fin.cases with
    | zero => simp [cellDigit,readDigit,split_correct]
    | succ i => simp [cellDigit,readDigit,split_correct,ih]

theorem suffix_fit (M : Machine states alphabet) (n j : ℕ) (h : j ≤ workSize M n) :
    alphabet^j < 2^wordBits M n :=
  (Nat.pow_le_pow_right (Nat.zero_lt_of_lt M.blank.isLt) h).trans_lt
    (scalar_fit M n _ (by simp))

def workDigit (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (t : Fin (alphabet^workSize M n)) (i : Fin (workSize M n)) : Fin alphabet :=
  cellDigit (width_pos M n) L.alphabetSize L.workSizeWord.val.val L.workSizeWord.val.isLt
    (by simpa only [L.workSizeWord.property] using suffix_fit M n)
    (L.workSizeWord.property.symm ▸ t) (L.workSizeWord.property.symm ▸ i)

theorem workDigit_correct (M : Machine states alphabet) (n : ℕ) (L : Layout M n)
    (t : Fin (alphabet^workSize M n)) (i : Fin (workSize M n)) :
    workDigit M n L t i = readDigit alphabet (workSize M n) t i := by
  unfold workDigit
  rw [cellDigit_correct]
  have transport (m k : ℕ) (h : m = k) (t : Fin (alphabet^k)) (i : Fin k) :
      readDigit alphabet m (h.symm ▸ t) (h.symm ▸ i) = readDigit alphabet k t i := by
    cases h
    rfl
  exact transport _ _ L.workSizeWord.property t i

end Grid.LogGraph.Run
