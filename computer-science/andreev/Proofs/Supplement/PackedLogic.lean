import PackedLane
import PackedProduct

namespace Andreev.SixCheck

theorem packed_bit (w M i k : ℕ) :
    (packedRow w M i).testBit k = (decide (k < w) && M.testBit (w*i+k)) := by
  rw [packedRow_eq, ← Nat.pow_mul, ← Nat.shiftRight_eq_div_pow,
    Nat.testBit_mod_two_pow,Nat.testBit_shiftRight]

theorem packed_xor (w M N i : ℕ) :
    packedRow w (M ^^^ N) i = packedRow w M i ^^^ packedRow w N i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [packed_bit, Nat.testBit_xor]
  cases decide (k < w) <;> simp

theorem packed_and (w M N i : ℕ) :
    packedRow w (M &&& N) i = packedRow w M i &&& packedRow w N i := by
  apply Nat.eq_of_testBit_eq
  intro k
  simp only [packed_bit,Nat.testBit_and]
  cases decide (k < w) <;> simp

theorem packed_single {w : ℕ} (hw : 0 < w) (i j : ℕ) :
    packedRow w (1 <<< (w*j)) i = if i = j then 1 else 0 := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [packed_bit,Nat.one_shiftLeft]
  by_cases h : i = j
  · subst j
    rw [if_pos rfl]
    by_cases hz : k = 0
    · subst k
      simp [hw,Nat.testBit_two_pow_self]
    · rw [Nat.testBit_two_pow_of_ne (by omega : w*i ≠ w*i+k)]
      have := Nat.testBit_two_pow_of_ne (n := 0) (m := k) (Ne.symm hz)
      simpa using this.symm
  · rw [if_neg h,Nat.zero_testBit]
    by_cases hk : k < w
    · have hne : w*j ≠ w*i+k := by
        rcases lt_or_gt_of_ne h with h|h
        · have g := Nat.mul_le_mul_left w (show i + 1 ≤ j from h)
          rw [Nat.mul_succ] at g
          omega
        · have g := Nat.mul_lt_mul_of_pos_left h hw
          omega
      simp [Nat.testBit_two_pow_of_ne hne]
    · simp [hk]

theorem packed_select {w : ℕ} (hw : 0 < w) (n i j M : ℕ) :
    let a := (M >>> j) &&& packedLanes w n
    packedRow w (a ^^^ (a &&& (1 <<< (w*j)))) i ≤ 1 := by
  intro a
  rw [packed_xor,packed_and w a (1 <<< (w*j)) i,packed_single hw]
  have sub : packedRow w a i ≤ 1 := by
    dsimp only [a]
    rw [packed_and,packedLanes_row hw]
    split
    · change packedRow w (M >>> j) i &&& (2^0) ≤ 1
      rw [Nat.and_two_pow]
      cases Nat.testBit (packedRow w (M >>> j) i) 0 <;> decide
    · simp
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp sub with h|h <;>
    rw [h] <;> split <;> decide

#print axioms packed_bit
#print axioms packed_xor
#print axioms packed_and
#print axioms packed_single
#print axioms packed_select

end Andreev.SixCheck
