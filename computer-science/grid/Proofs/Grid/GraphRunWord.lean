import Grid.GraphTapeAllocation

/-! Fixed-width words for the graph reducer. Arithmetic uses a ripple pass
on the digits of its operands. The executable definitions never call
`Nat.size`. -/
namespace Grid.LogGraph.Run
open Grid.CircuitTape

abbrev Word (w : ℕ) := Fin (2^w)

def lowDigits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, n => decide (n%2 = 1) :: lowDigits w (n/2)

@[simp] theorem lowDigits_length (w n : ℕ) : (lowDigits w n).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [lowDigits,ih]

theorem lowDigits_value {w n : ℕ} (h : n < 2^w) :
    littleValue (lowDigits w n) = n := by
  induction w generalizing n with
  | zero => have : n = 0 := by simpa using h
            subst n
            rfl
  | succ w ih =>
    rw [pow_succ] at h
    simp only [lowDigits,littleValue,ih (n:=n/2) (by omega)]
    by_cases h : n%2 = 1 <;> simp [h,Bool.toNat] <;> omega

def lowPass : ℕ → ℕ → List Bool → List Bool
  | 0, _, out => out
  | j+1, n, out => lowPass j (n/2) (decide (n%2 = 1) :: out)

theorem lowPass_value (j n : ℕ) (out : List Bool) :
    lowPass j n out = (lowDigits j n).reverse ++ out := by
  induction j generalizing n out with
  | zero => rfl
  | succ j ih => rw [lowPass,lowDigits,ih,List.reverse_cons,List.append_assoc]; rfl

theorem lowPass_space (j n : ℕ) (out : List Bool) :
    (lowPass j n out).length = j + out.length := by
  rw [lowPass_value,List.length_append,List.length_reverse,lowDigits_length]

def Word.digits {w : ℕ} (a : Word w) : List Bool := (lowPass w a.val []).reverse

theorem Word.digits_spec {w : ℕ} (a : Word w) : a.digits = lowDigits w a.val := by
  simp [Word.digits,lowPass_value]

@[simp] theorem Word.digits_length {w : ℕ} (a : Word w) : a.digits.length = w := by
  rw [Word.digits_spec,lowDigits_length]

@[simp] theorem Word.digits_value {w : ℕ} (a : Word w) : littleValue a.digits = a.val := by
  rw [Word.digits_spec,lowDigits_value a.isLt]

/-- The arithmetic pass retains two unread operand suffixes, the bits
already written into its result and a single carry. The invariant
holds at every recursive entry. -/
def rippleIn {w : ℕ} : (a b out : List Bool) →
    a.length+out.length ≤ w → b.length+out.length ≤ w → Bool → List Bool × Bool
  | x::a, y::b, out, ha, hb, carry =>
    let t := x.toNat+y.toNat+carry.toNat
    let s := decide (t%2 = 1) :: out
    have hh : s.length = out.length+1 := rfl
    have h₁ : a.length+s.length ≤ w := by
      rw [hh]
      have h := List.length_cons x a
      omega
    have h₂ : b.length+s.length ≤ w := by
      rw [hh]
      have h := List.length_cons y b
      omega
    rippleIn a b s h₁ h₂ (decide (2 ≤ t))
  | _,_,out,_,_,carry => (out,carry)

theorem rippleIn_value {w : ℕ} (a b out : List Bool)
    (ha : a.length+out.length ≤ w) (hb : b.length+out.length ≤ w) (carry : Bool) :
    rippleIn a b out ha hb carry = ripplePut (fun l bit => bit::l) a b carry out := by
  induction a generalizing b out carry with
  | nil => cases b <;> rfl
  | cons x a ih =>
    cases b with
    | nil => rfl
    | cons y b => simp only [rippleIn,ripplePut,ih]

private theorem reverse_fold {α : Type} (L a : List α) :
    (L.foldl (fun r b => b::r) a).reverse = a.reverse ++ L := by
  induction L generalizing a with
  | nil => simp
  | cons l L ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,List.append_assoc,List.singleton_append]

def rippleRun {w : ℕ} (a b : List Bool) (ha : a.length ≤ w) (hb : b.length ≤ w)
    (carry : Bool) : List Bool × Bool :=
  let r := rippleIn a b [] ha hb carry
  (r.1.reverse,r.2)

theorem rippleRun_value {w : ℕ} (a b : List Bool) (ha : a.length ≤ w) (hb : b.length ≤ w)
    (carry : Bool) : rippleRun a b ha hb carry = rippleAdd a b carry := by
  simp only [rippleRun,rippleIn_value,ripplePut_spec,reverse_fold,List.reverse_nil,List.nil_append]

def lowValue (ds : List Bool) : ℕ := ScanDigits.decode ds.reverse

theorem lowValue_spec (ds : List Bool) : lowValue ds = littleValue ds := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    simp only [lowValue,ScanDigits.decode,List.reverse_cons,List.foldl_append,List.foldl_cons,
      List.foldl_nil,ScanDigits.shiftBit,littleValue] at *
    omega

def ofDigits {w : ℕ} (ds : List Bool) (h : ds.length = w) : Word w :=
  ⟨lowValue ds,by rw [lowValue_spec]; exact h ▸ littleValue_lt ds⟩

def zero (w : ℕ) : Word w := ⟨0,Nat.two_pow_pos w⟩

def widen {w z : ℕ} (h : w ≤ z) (a : Word w) : Word z :=
  ⟨a.val,a.isLt.trans_le (Nat.pow_le_pow_right (by decide) h)⟩

def plus {w : ℕ} (a b : Word w) : Word w × Bool :=
  let r := rippleRun a.digits b.digits (le_of_eq a.digits_length) (le_of_eq b.digits_length) false
  (ofDigits r.1 (by
    dsimp only [r]
    rw [rippleRun_value,(rippleAdd_spec a.digits b.digits false (by simp)).1]
    simp),r.2)

theorem plus_value {w : ℕ} (a b : Word w) :
    (plus a b).1.val + 2^w * (plus a b).2.toNat = a.val + b.val := by
  simpa only [plus,ofDigits,lowValue_spec,rippleRun_value,Word.digits_length,Word.digits_value,Bool.toNat,add_zero] using
    (rippleAdd_spec a.digits b.digits false (by simp)).2

def diff {w : ℕ} (a b : Word w) : Word w × Bool :=
  let r := rippleRun a.digits (b.digits.map Bool.not) (le_of_eq a.digits_length) (by simp) true
  (ofDigits r.1 (by
    dsimp only [r]
    rw [rippleRun_value,(rippleAdd_spec a.digits (b.digits.map Bool.not) true (by simp)).1]
    simp),r.2)

theorem diff_carry {w : ℕ} (a b : Word w) : (diff a b).2 = true ↔ b.val ≤ a.val := by
  let r := rippleAdd a.digits (b.digits.map Bool.not) true
  have hc := littleValue_complement b.digits
  obtain ⟨hl,he⟩ := rippleAdd_spec a.digits (b.digits.map Bool.not) true (by simp)
  have hr : r.1.length = w := hl.trans (Word.digits_length a)
  have ht := (littleValue_lt r.1).trans_le (le_of_eq (congrArg (2^·) hr))
  change littleValue r.1 < 2^w at ht
  rw [Word.digits_length,Word.digits_value] at hc
  rw [Word.digits_length,Word.digits_value] at he
  simp only [diff,rippleRun_value]
  change r.2 = true ↔ _
  change littleValue r.1 + 2^w * r.2.toNat =
    a.val + littleValue (b.digits.map Bool.not) + 1 at he
  cases h : r.2
  · have hh : ¬b.val ≤ a.val := by simp [h,Bool.toNat] at he; omega
    exact iff_of_false (by decide) hh
  · have hh : b.val ≤ a.val := by simp [h,Bool.toNat] at he; omega
    exact iff_of_true rfl hh

def add {w : ℕ} (a b : Word w) (_h : a.val+b.val < 2^w) : Word w := (plus a b).1

@[simp] theorem add_value {w : ℕ} (a b : Word w) (h : a.val+b.val < 2^w) :
    (add a b h).val = a.val+b.val := by
  have he := plus_value a b
  cases h' : (plus a b).2 <;> simp [h',Bool.toNat] at he <;> unfold add <;> omega

def sub {w : ℕ} (a b : Word w) (_h : b.val ≤ a.val) : Word w := (diff a b).1

@[simp] theorem sub_value {w : ℕ} (a b : Word w) (h : b.val ≤ a.val) :
    (sub a b h).val = a.val-b.val := by
  unfold sub diff ofDigits
  simpa only [Word.digits_value,rippleRun_value,lowValue_spec] using
    (ripple_subtract a.digits b.digits (by simp) (by simpa only [Word.digits_value] using h)).1

def less {w : ℕ} (a b : Word w) : Bool := !(diff a b).2

@[simp] theorem less_true {w : ℕ} (a b : Word w) : less a b = true ↔ a.val < b.val := by
  rw [less, Bool.not_eq_true']
  have hh (t : Bool) : t = false ↔ ¬t = true := by cases t <;> decide
  rw [hh,diff_carry]
  exact Nat.not_le

def wordEq {w : ℕ} (a b : Word w) : Bool := !less a b && !less b a

@[simp] theorem wordEq_true {w : ℕ} (a b : Word w) : wordEq a b = true ↔ a = b := by
  have hh (t : Bool) : (!t) = true ↔ ¬t = true := by cases t <;> decide
  rw [wordEq,Bool.and_eq_true,hh,hh,less_true,less_true,Fin.ext_iff]
  omega

end Grid.LogGraph.Run
