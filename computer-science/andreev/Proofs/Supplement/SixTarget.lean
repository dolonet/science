import SixAnswer
import SixAddresses

namespace Andreev.SixCheck

open scoped BigOperators

def targetBits (z x y : Bool) (u : Fin 64) (i : ℕ) : ZMod 2 :=
  ∑ j : Fin 9, settings z x y u j * wt (rhsCode j.val) i

private theorem wt_zero_of_lt_pow (w i : ℕ) (h : w < 2 ^ i) : wt w i = 0 := by
  simp [wt, Nat.testBit_lt_two_pow h]

private theorem wt_shift_window (w s n i : ℕ) (hw : w < 2 ^ n) :
    wt (w <<< s) i = if s ≤ i ∧ i < s + n then wt w (i - s) else 0 := by
  by_cases hs : s ≤ i
  · by_cases hi : i < s + n
    · simp [wt, Nat.testBit_shiftLeft, hs, hi]
    · have hp : w < 2 ^ (i - s) :=
        hw.trans_le (Nat.pow_le_pow_of_le_right (by decide) (by omega))
      simp [wt, Nat.testBit_shiftLeft, hs, hi, Nat.testBit_lt_two_pow hp]
  · simp [wt, Nat.testBit_shiftLeft, hs]

private theorem program_bit_zero (u : Fin 64) (i : ℕ) (hi : 626 ≤ i) :
    wt u.val (i - 620) = 0 := by
  have hu : u.val < 2 ^ 6 := by
    rw [show (2 : ℕ) ^ 6 = 64 by decide]
    exact u.isLt
  exact wt_zero_of_lt_pow _ _
    (hu.trans_le (Nat.pow_le_pow_of_le_right (by decide) (by omega)))

private def onBit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem onBit_mul (b : Bool) (a : ZMod 2) :
    onBit b * a = if b then a else 0 := by
  cases b <;> simp [onBit]

private theorem target_sum (z x y : Bool) (u : Fin 64) (i : ℕ) :
    targetBits z x y u i =
      onBit z * wt (436 <<< 570) i +
      onBit x * wt (436 <<< 580) i +
      onBit y * wt (70 <<< 590) i +
      onBit (u.val.testBit 0) * wt (1 <<< 620) i +
      onBit (u.val.testBit 1) * wt (1 <<< 621) i +
      onBit (u.val.testBit 2) * wt (1 <<< 622) i +
      onBit (u.val.testBit 3) * wt (1 <<< 623) i +
      onBit (u.val.testBit 4) * wt (1 <<< 624) i +
      onBit (u.val.testBit 5) * wt (1 <<< 625) i := by
  simp only [targetBits, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc, ← add_assoc]
  rfl

theorem target_bits (z x y : Bool) (u : Fin 64) (i : ℕ) :
    targetBits z x y u i =
      if i < 570 then 0
      else if i < 600 then
        (if (if i < 580 then z else if i < 590 then x else y) then
          wt (if i < 590 then 436 else 70) (i % 10) else 0)
      else if i < 620 then 0
      else wt u.val (i - 620) := by
  rw [target_sum,
    wt_shift_window 436 570 10 i (by decide), wt_shift_window 436 580 10 i (by decide),
    wt_shift_window 70 590 10 i (by decide),
    wt_shift_window 1 620 1 i (by decide), wt_shift_window 1 621 1 i (by decide),
    wt_shift_window 1 622 1 i (by decide), wt_shift_window 1 623 1 i (by decide),
    wt_shift_window 1 624 1 i (by decide), wt_shift_window 1 625 1 i (by decide)]
  by_cases h570 : i < 570
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero]
  by_cases h600 : i < 600
  · interval_cases i <;> simp [wt, onBit]
  by_cases h620 : i < 620
  · simp (disch := omega) only [if_pos, if_neg, mul_zero, add_zero]
  by_cases h626 : i < 626
  · interval_cases i <;> simp [wt, onBit]
  · simp (disch := omega) only [if_neg, mul_zero, add_zero, program_bit_zero]

theorem target_bits_zero (z x y : Bool) (u : Fin 64) (i : ℕ) (hi : 626 ≤ i) :
    targetBits z x y u i = 0 := by
  rw [target_bits, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  exact program_bit_zero u i hi

end Andreev.SixCheck

#print axioms Andreev.SixCheck.target_bits
#print axioms Andreev.SixCheck.target_bits_zero
