import BitFrame

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

private theorem word_append (e : BitFrame F m) (n v : ℕ) (b : Bool) :
    e.word (n + 1) (2 * v + b.toNat) =
      e.alpha * e.word n v + scalarBit b • (1 : F) := by
  have rem : (2 * v + b.toNat) % 2 = b.toNat := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  have low : (2 * v + b.toNat).testBit 0 = b := by
    rw [Nat.testBit_zero, rem]
    cases b <;> decide
  have div : (2 * v + b.toNat) / 2 = v := by
    cases b <;> simp only [Bool.toNat_false, Bool.toNat_true] <;> omega
  simp only [word, put, Nat.zero_add, Fin.sum_univ_succ, Fin.val_zero, low, pow_zero,
    Fin.val_succ, Nat.testBit_succ, div]
  rw [add_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ', mul_smul_comm]

theorem word_shift (e : BitFrame F m) (n v : ℕ) (hv : v < 2 ^ n) (b : Bool) :
    e.alpha * e.word n v + scalarBit b • (1 : F) =
      e.word n ((2 * v + b.toNat) % 2 ^ n) +
        scalarBit (decide (2 ^ n ≤ 2 * v + b.toNat)) • e.alpha ^ n := by
  let w := 2 * v + b.toNat
  have hbound : w < 2 ^ n + 2 ^ n := by
    cases b <;> simp only [w, Bool.toNat_false, Bool.toNat_true] <;> omega
  have high : w.testBit n = decide (2 ^ n ≤ w) := by
    rw [Nat.testBit_to_div_mod]
    by_cases h : 2 ^ n ≤ w
    · have hrest : w - 2 ^ n < 2 ^ n := by omega
      rw [Nat.div_eq_sub_div (Nat.two_pow_pos _) h, Nat.div_eq_of_lt hrest]
      simp [h]
    · rw [Nat.div_eq_of_lt (Nat.lt_of_not_ge h)]
      simp [h]
  rw [← word_append]
  change e.word (n + 1) w =
    e.word n (w % 2 ^ n) + scalarBit (decide (2 ^ n ≤ w)) • e.alpha ^ n
  simp only [word, put, Nat.zero_add, Fin.sum_univ_castSucc, Fin.val_last, high]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp [i.isLt]

end BitFrame

#print axioms Andreev.Bit.BitFrame.word_shift

end Andreev.Bit
