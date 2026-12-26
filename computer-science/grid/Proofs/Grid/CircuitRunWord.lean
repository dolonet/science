import Grid.CircuitRunSize

/-! Working registers hold fixed-length binary words. Ripple addition and
subtraction read and write digits in low-to-high order. -/
namespace Grid.CircuitRun
open Grid.ScanDigits Grid.CircuitTape

abbrev Word (w : ℕ) := {l : List Bool // l.length = w}

def Word.value {w : ℕ} (a : Word w) : ℕ := littleValue a.val

theorem Word.fits {w : ℕ} (a : Word w) : a.value < 2 ^ w := by
  simpa only [Word.value, a.property] using littleValue_lt a.val

def Word.ofNat (w n : ℕ) : Word w :=
  ⟨(encode w n).reverse, by simp⟩

theorem Word.ofNat_value {w n : ℕ} (h : n < 2^w) : (Word.ofNat w n).value = n := by
  unfold Word.ofNat Word.value
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simpa using h
    subst n
    rfl
  | succ w ih =>
    rw [pow_succ] at h
    simp only [encode, List.reverse_append, List.reverse_singleton, List.singleton_append, littleValue]
    rw [ih (by omega)]
    by_cases hn : n % 2 = 1 <;> simp [hn, Bool.toNat] <;> omega

theorem word_injective {w : ℕ} : Function.Injective (@Word.value w) := by
  intro a b h
  obtain ⟨a,ha⟩ := a
  obtain ⟨b,hb⟩ := b
  apply Subtype.ext
  change littleValue a = littleValue b at h
  change a = b
  have he : a.length = b.length := ha.trans hb.symm
  clear ha hb w
  induction a generalizing b with
  | nil => cases b <;> simp_all
  | cons a as ih =>
    cases b with
    | nil => simp at he
    | cons b bs =>
      have hn : as.length = bs.length := by simpa using he
      simp only [littleValue] at h
      have ha : a.toNat ≤ 1 := by cases a <;> decide
      have hb : b.toNat ≤ 1 := by cases b <;> decide
      have h₁ : a = b := by
        cases a <;> cases b <;> simp_all [Bool.toNat] <;> omega
      have h₂ : littleValue as = littleValue bs := by rw [h₁] at h; omega
      rw [h₁,ih bs h₂ hn]

theorem Word.ofNat_back {w : ℕ} (a : Word w) : Word.ofNat w a.value = a :=
  word_injective (ofNat_value a.fits)

private theorem reverse_fold_booleans (l buf : List Bool) :
    (l.foldl (fun s a => a :: s) buf).reverse = buf.reverse ++ l := by
  induction l generalizing buf with
  | nil => simp
  | cons b l ih => simp [ih, List.reverse_cons, List.append_assoc]

def rippleWord {w : ℕ} (a b : Word w) (c : Bool) : Word w × Bool :=
  let r := ripplePut (fun s a => a :: s) a.val b.val c []
  have hr := ripplePut_spec (fun s a => a :: s) a.val b.val c []
  have hw := (rippleAdd_spec a.val b.val c (a.property.trans b.property.symm)).1
  (⟨r.1.reverse, by
    change (ripplePut _ _ _ _ []).1.reverse.length = w
    rw [hr]
    simpa [reverse_fold_booleans] using hw.trans a.property⟩, r.2)

theorem rippleWord_bits {w : ℕ} (a b : Word w) (c : Bool) :
    ((rippleWord a b c).1.val, (rippleWord a b c).2) = rippleAdd a.val b.val c := by
  change ((ripplePut (fun t v => v :: t) a.val b.val c []).1.reverse,
    (ripplePut (fun t v => v :: t) a.val b.val c []).2) = rippleAdd a.val b.val c
  rw [ripplePut_spec]
  simp [reverse_fold_booleans]

theorem rippleWord_value {w : ℕ} (a b : Word w) (c : Bool) :
    let r := rippleWord a b c
    r.1.value + 2^w * r.2.toNat = a.value + b.value + c.toNat := by
  dsimp only [Word.value]
  have h := rippleWord_bits a b c
  have h₁ : (rippleWord a b c).1.val = (rippleAdd a.val b.val c).1 := congrArg Prod.fst h
  have h₂ : (rippleWord a b c).2 = (rippleAdd a.val b.val c).2 := congrArg Prod.snd h
  rw [h₁,h₂]
  simpa only [a.property] using (rippleAdd_spec a.val b.val c (a.property.trans b.property.symm)).2

def Word.add {w : ℕ} (a b : Word w) : Option (Word w) :=
  let r := rippleWord a b false
  if r.2 then none else some r.1

theorem Word.add_exact {w : ℕ} (a b : Word w) (h : a.value+b.value < 2^w) :
    a.add b = some (Word.ofNat w (a.value+b.value)) := by
  have hv := rippleWord_value a b false
  dsimp only at hv
  by_cases hc : (rippleWord a b false).2 = true
  · have H : (rippleWord a b false).1.value + 2^w = a.value+b.value := by
      rw [hc] at hv
      change (rippleWord a b false).1.value + 2^w * 1 = a.value+b.value+0 at hv
      simpa only [mul_one, add_zero] using hv
    omega
  · have hf := Bool.eq_false_of_not_eq_true hc
    have H : (rippleWord a b false).1.value = a.value+b.value := by
      rw [hf] at hv
      change (rippleWord a b false).1.value + 2^w * 0 = a.value+b.value+0 at hv
      simpa only [mul_zero, add_zero] using hv
    simp only [Word.add, hc, if_false, Option.some.injEq]
    exact word_injective (H.trans (Word.ofNat_value h).symm)

def Word.complement {w : ℕ} (a : Word w) : Word w :=
  ⟨a.val.map Bool.not, by simp [a.property]⟩

def Word.sub {w : ℕ} (a b : Word w) : Option (Word w) :=
  let r := rippleWord a b.complement true
  if r.2 then some r.1 else none

theorem Word.sub_exact {w : ℕ} (a b : Word w) (h : b.value ≤ a.value) :
    a.sub b = some (Word.ofNat w (a.value-b.value)) := by
  have hb : a.value-b.value < 2^w := (Nat.sub_le ..).trans_lt a.fits
  have Hr := ripple_subtract a.val b.val (a.property.trans b.property.symm) h
  have he := rippleWord_bits a b.complement true
  have h₁ : (rippleWord a b.complement true).1.value = a.value-b.value := by
    unfold Word.value
    have H : (rippleWord a b.complement true).1.val = (rippleAdd a.val b.complement.val true).1 :=
      congrArg Prod.fst he
    rw [H]
    exact Hr.1
  have h₂ : (rippleWord a b.complement true).2 = true := (congrArg Prod.snd he).trans Hr.2
  simp only [Word.sub, h₂, if_true, Option.some.injEq]
  exact word_injective (h₁.trans (Word.ofNat_value hb).symm)

end Grid.CircuitRun
