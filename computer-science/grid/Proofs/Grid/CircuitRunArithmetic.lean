import Grid.CircuitRunWord

/-! Bounded comparison, multiplication and division. The arithmetic loops
are composed from reads, the ripple adder, and the ripple subtractor.
The decreasing counters are bounded by the initial operands. -/
namespace Grid.CircuitRun
open Grid.CircuitTape

def compareLow : List Bool → List Bool → Bool → Bool
  | a :: as, b :: bs, tied => compareLow as bs (if a = b then tied else !a)
  | _, _, tied => tied

theorem compareLow_spec (a b : List Bool) (tied : Bool) (h : a.length = b.length) :
    compareLow a b tied =
      if littleValue a = littleValue b then tied else decide (littleValue a < littleValue b) := by
  induction a generalizing b tied with
  | nil => cases b <;> simp_all [compareLow, littleValue]
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      have he : as.length = bs.length := by simpa using h
      rw [compareLow, ih _ _ he]
      simp only [littleValue]
      have ha : a.toNat ≤ 1 := by cases a <;> decide
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      rcases lt_trichotomy (littleValue as) (littleValue bs) with hlt | heq | hgt
      · rw [if_neg hlt.ne, decide_eq_true_eq.mpr hlt]
        rw [if_neg (by omega), decide_eq_true_eq.mpr (by omega)]
      · rw [if_pos heq]
        cases a <;> cases b <;> simp [heq, Bool.toNat]
      · have hnot : ¬ littleValue as < littleValue bs := by omega
        have hne : a.toNat + 2 * littleValue as ≠ b.toNat + 2 * littleValue bs := by omega
        have hnot' : ¬ a.toNat + 2 * littleValue as < b.toNat + 2 * littleValue bs := by omega
        simp [hgt.ne', hnot, hne, hnot']

def Word.le {w : ℕ} (a b : Word w) : Bool := compareLow a.val b.val true

theorem Word.le_spec {w : ℕ} (a b : Word w) : a.le b = true ↔ a.value ≤ b.value := by
  unfold Word.le Word.value
  rw [compareLow_spec _ _ _ (a.property.trans b.property.symm)]
  split
  · simp_all
  · simp
    omega

def Word.mulLoop {w : ℕ} (a : Word w) : ℕ → Word w → Option (Word w)
  | 0, acc => some acc
  | j+1, acc => (acc.add a).bind (mulLoop a j)

theorem Word.mulLoop_spec {w : ℕ} (a acc : Word w) (j : ℕ)
    (h : acc.value + a.value*j < 2 ^ w) :
    a.mulLoop j acc = some (Word.ofNat w (acc.value + a.value*j)) := by
  induction j generalizing acc with
  | zero => simp [Word.mulLoop, Word.ofNat_back]
  | succ j ih =>
    rw [Word.mulLoop]
    have hv : acc.value+a.value < 2^w :=
      (Nat.le_add_right _ (a.value*j)).trans_lt (by
        simpa [Nat.mul_succ,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h)
    rw [Word.add_exact acc a hv, Option.some_bind, ih]
    · congr 2
      rw [Word.ofNat_value hv, Nat.mul_succ]
      omega
    · rw [Word.ofNat_value hv, Nat.mul_succ] at *
      omega

def Word.mul {w : ℕ} (a b : Word w) : Option (Word w) :=
  a.mulLoop b.value (Word.ofNat w 0)

theorem Word.mul_exact {w : ℕ} (a b : Word w) (h : a.value*b.value < 2^w) :
    a.mul b = some (Word.ofNat w (a.value*b.value)) := by
  have hz : (Word.ofNat w 0).value = 0 := Word.ofNat_value (by positivity)
  rw [Word.mul, Word.mulLoop_spec _ _ _ (by simpa only [hz, zero_add] using h), hz, zero_add]

def Word.divLoop {w : ℕ} (d : Word w) : ℕ → Word w → Word w → Option (Word w × Word w)
  | 0, left, quo => some (quo,left)
  | fuel+1, left, quo =>
    if d.le left then do
      let left ← left.sub d
      let quo ← quo.add (Word.ofNat w 1)
      divLoop d fuel left quo
    else
      some (quo,left)

theorem Word.divLoop_spec {w : ℕ} (d left quo : Word w) (j : ℕ)
    (hd : 0 < d.value) (h : quo.value*d.value+left.value < 2^w) :
    let a := divideLoop d.value j left.value quo.value
    d.divLoop j left quo = some (Word.ofNat w a.1,Word.ofNat w a.2) := by
  induction j generalizing left quo with
  | zero => simp [Word.divLoop, divideLoop, Word.ofNat_back]
  | succ j ih =>
    simp only [Word.divLoop, divideLoop]
    by_cases hr : d.value ≤ left.value
    · have h₁ : left.value-d.value < 2^w := (Nat.sub_le ..).trans_lt left.fits
      have h₂ : quo.value+1 < 2^w := by
        have hh : quo.value+1 ≤ (quo.value+1)*d.value := Nat.le_mul_of_pos_right _ hd
        rw [Nat.add_mul, one_mul] at hh
        omega
      have hone : 1 < 2^w := (Nat.succ_le_of_lt hd).trans_lt d.fits
      have ha : quo.value + (Word.ofNat w 1).value < 2^w := by simpa only [Word.ofNat_value hone] using h₂
      rw [if_pos ((Word.le_spec ..).mpr hr), if_pos hr, Word.sub_exact _ _ hr, Word.add_exact _ _ ha]
      change d.divLoop j (Word.ofNat w (left.value-d.value))
        (Word.ofNat w (quo.value+(Word.ofNat w 1).value)) = _
      rw [Word.ofNat_value hone, ih]
      · simp only [Word.ofNat_value h₁, Word.ofNat_value h₂]
      · rw [Word.ofNat_value h₁, Word.ofNat_value h₂, Nat.add_mul, one_mul]
        omega
    · rw [if_neg (fun h => hr ((Word.le_spec ..).mp h)), if_neg hr]
      simp [Word.ofNat_back]

def Word.divMod {w : ℕ} (a d : Word w) : Option (Word w × Word w) :=
  d.divLoop a.value a (Word.ofNat w 0)

theorem Word.divMod_exact {w : ℕ} (a d : Word w) (hd : 0 < d.value) :
    a.divMod d = some (Word.ofNat w (a.value/d.value), Word.ofNat w (a.value%d.value)) := by
  have hz : (Word.ofNat w 0).value = 0 := Word.ofNat_value (by positivity)
  have he := Word.divLoop_spec d a (Word.ofNat w 0) a.value hd (by
    simpa only [hz, zero_mul, zero_add] using a.fits)
  simpa only [Word.divMod, hz, divide_exact _ _ hd] using he

def Word.powLoop {w : ℕ} (base : Word w) : ℕ → Word w → Option (Word w)
  | 0, acc => some acc
  | j+1, acc => (acc.mul base).bind (powLoop base j)

theorem Word.powLoop_exact {w : ℕ} (base acc : Word w) (j : ℕ) (hb : 0 < base.value)
    (h : acc.value * base.value^j < 2^w) :
    base.powLoop j acc = some (Word.ofNat w (acc.value * base.value^j)) := by
  induction j generalizing acc with
  | zero => simp [Word.powLoop, Word.ofNat_back]
  | succ j ih =>
    have he : acc.value*base.value*base.value^j = acc.value*base.value^(j+1) := by
      rw [pow_succ]
      ac_rfl
    have hl : acc.value*base.value < 2^w :=
      (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)).trans_lt (he.symm ▸ h)
    rw [Word.powLoop, Word.mul_exact _ _ hl, Option.some_bind, ih]
    · rw [Word.ofNat_value hl, he]
    · rw [Word.ofNat_value hl, he]
      exact h

end Grid.CircuitRun
