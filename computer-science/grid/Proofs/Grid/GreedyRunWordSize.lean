import Grid.GreedyRunIncrement
import Grid.GreedyRunFrameMeter

/-! Relate the little-endian stack register to the big-endian signed
DNF stream, including a one-digit encoding of zero. -/
namespace Grid.GreedyRun.Increment
open ApproxRun Pipeline.Binary ScanDigits

theorem value_lt_pow (bs : List Bool) : value bs < 2^bs.length := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    rw [value_cons,List.length_cons,pow_succ]
    have hb := toNat_bound b
    omega

theorem proper_pow_le {bs : List Bool} (h : Canonical bs) (hn : bs ≠ []) : 2^(bs.length-1) ≤ value bs := by
  induction bs with
  | nil => contradiction
  | cons b bs ih =>
    cases bs with
    | nil => have hb := h.2 rfl; subst b; decide
    | cons x xs =>
      have h := ih h.1 (List.cons_ne_nil _ _)
      have hh : 2^xs.length ≤ value (x::xs) := by
        simpa only [List.length_cons,Nat.add_sub_cancel] using h
      change 2^(xs.length+1) ≤ b.toNat+2*value (x::xs)
      rw [pow_succ]
      omega

theorem proper_size {bs : List Bool} (h : Canonical bs) : bs.length = (value bs).size := by
  by_cases hn : bs = []
  · subst bs; rfl
  · have hh := proper_pow_le h hn
    have hl : 0 < bs.length := List.length_pos.mpr hn
    apply Nat.le_antisymm
    · have hsize := Nat.lt_size.mpr hh
      omega
    · exact Nat.size_le.mpr (value_lt_pow bs)

def paddedNumeral (m : ℕ) : List Bool := if m = 0 then [false] else numeral m

theorem paddedNumeral_value (m : ℕ) : value (paddedNumeral m) = m := by
  by_cases hm : m = 0 <;> simp [paddedNumeral,hm,value]

theorem paddedNumeral_length (m : ℕ) : (paddedNumeral m).length = outputWidth m := by
  by_cases hm : m = 0
  · subst m; rfl
  · rw [paddedNumeral,if_neg hm,proper_size (numeral_proper m),numeral_value,
      ← BudgetVerify.binaryWidth_eq,BudgetVerify.binaryWidth,if_neg hm,outputWidth]

theorem encode_stack (bs : List Bool) : encode bs.length (value bs) = bs.reverse := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons,encode,List.reverse_cons,← tail_value,← head_value]
    simpa only [List.tail_cons,List.headD_cons] using congrArg (· ++ [b]) ih

theorem inc_fixed_length (bs : List Bool) (h : value bs+1 < 2^bs.length) :
    (inc bs).length = bs.length := by
  induction bs with
  | nil => simp at h
  | cons b bs ih =>
    cases b
    · rfl
    · have h' : value bs+1 < 2^bs.length := by
        simp only [value_cons,Bool.toNat_true,List.length_cons,pow_succ] at h
        omega
      simp [inc,ih h']

end Grid.GreedyRun.Increment
