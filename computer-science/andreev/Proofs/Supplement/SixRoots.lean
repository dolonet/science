import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.Ring

namespace Andreev.SixCheck

/-- The equation for the first parameter forces it to be fixed by the tenth Frobenius power. -/
theorem alpha_pow_1024 {R : Type*} [CommRing R] [CharP R 2] (a : R)
    (ha : a ^ 10 = a ^ 3 + 1) : a ^ 1024 = a := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have two_zero : (2 : R) = 0 := CharTwo.two_eq_zero
  have square_add (x y : R) : (x + y) ^ 2 = x ^ 2 + y ^ 2 := add_pow_char R x y
  have reduce (n : ℕ) : a ^ (10 + n) = a ^ (3 + n) + a ^ n := by
    rw [pow_add a 10, ha, add_mul, one_mul, ← pow_add]
  have h11 : a ^ 11 = a ^ 4 + a := by simpa only [pow_one] using reduce 1
  have h12 : a ^ 12 = a ^ 5 + a ^ 2 := reduce 2
  have h16 : a ^ 16 = a ^ 9 + a ^ 6 := reduce 6
  have h18 : a ^ 18 = a ^ 4 + a + a ^ 8 := (reduce 8).trans (congrArg (· + a ^ 8) h11)
  -- Square the reduced expression at each step, keeping its degree below ten.
  have h32 : a ^ 32 = a + a ^ 2 + a ^ 4 + a ^ 5 + a ^ 8 := by
    rw [show a ^ 32 = (a ^ 16) ^ 2 from pow_mul a 16 2, h16]
    simp only [square_add, ← pow_mul, Nat.reduceMul, h12, h18]
    ring
  have h64 : a ^ 64 = 1 + a ^ 2 + a ^ 3 + a ^ 4 + a ^ 6 + a ^ 8 + a ^ 9 := by
    rw [show a ^ 64 = (a ^ 32) ^ 2 from pow_mul a 32 2, h32]
    simp only [square_add, ← pow_mul, Nat.reduceMul, ha, h16]
    ring
  have h128 : a ^ 128 = 1 + a + a ^ 2 + a ^ 5 + a ^ 9 := by
    rw [show a ^ 128 = (a ^ 64) ^ 2 from pow_mul a 64 2, h64]
    simp only [square_add, ← pow_mul, Nat.reduceMul, h12, h16, h18, one_pow]
    ring_nf
    simp only [two_zero, mul_zero, zero_mul, add_zero, zero_add]
  have h256 : a ^ 256 = a + a ^ 2 + a ^ 3 + a ^ 8 := by
    rw [show a ^ 256 = (a ^ 128) ^ 2 from pow_mul a 128 2, h128]
    simp only [square_add, ← pow_mul, Nat.reduceMul, ha, h18, one_pow]
    ring_nf
    simp only [two_zero, mul_zero, zero_mul, add_zero, zero_add]
  have h512 : a ^ 512 = a ^ 2 + a ^ 4 + a ^ 9 := by
    rw [show a ^ 512 = (a ^ 256) ^ 2 from pow_mul a 256 2, h256]
    simp only [square_add, ← pow_mul, Nat.reduceMul, h16]
    ring_nf
    simp only [two_zero, mul_zero, zero_mul, add_zero, zero_add]
  rw [show a ^ 1024 = (a ^ 512) ^ 2 from pow_mul a 512 2, h512]
  simp only [square_add, ← pow_mul, Nat.reduceMul, h18]
  ring_nf
  simp only [two_zero, mul_zero, zero_mul, add_zero, zero_add]

open Polynomial

private theorem exists_preimage_of_pow_card {K L : Type*} [Field K] [Fintype K]
    [Field L] [Algebra K L] (x : L) (hx : x ^ Fintype.card K = x) :
    ∃ a : K, algebraMap K L a = x := by
  let f : K[X] := X ^ Fintype.card K - X
  have hf : f ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have hsplit : f.Splits (algebraMap K K) := (FiniteField.isSplittingField_sub K K).splits
  have hroot : x ∈ f.rootSet L := (mem_rootSet_of_ne hf).2 (by
    simpa only [f, aeval_def, eval₂_sub, eval₂_X_pow, eval₂_X, sub_eq_zero] using hx)
  rw [← image_rootSet hsplit (Algebra.ofId K L)] at hroot
  obtain ⟨a, _, ha⟩ := hroot
  exact ⟨a, ha⟩

private theorem beta_pow_1048576 {R : Type*} [Field R] [CharP R 2] (a b : R)
    (ha : a ^ 1024 = a) (hb : b ^ 2 + b = a ^ 7) : b ^ 1048576 = b := by
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have frobenius_add (x y : R) : (x + y) ^ 1024 = x ^ 1024 + y ^ 1024 :=
    add_pow_char_pow R (p := 2) (n := 10) x y
  have hbFixed : (b ^ 1024) ^ 2 + b ^ 1024 = b ^ 2 + b := by
    calc
      _ = (b ^ 2 + b) ^ 1024 := by
        rw [frobenius_add, ← pow_mul, ← pow_mul]
      _ = a ^ 7 := by rw [hb, ← pow_mul, Nat.mul_comm 7 1024, pow_mul, ha]
      _ = _ := hb.symm
  have hdiff : (b ^ 1024 - b) ^ 2 + (b ^ 1024 - b) = 0 := by
    rw [sub_pow_char R (p := 2), sub_add_sub_comm, hbFixed, sub_self]
  let d := b ^ 1024 + b
  have hd : d ^ 2 = d := by
    simpa only [d, sub_eq_add_neg, CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hdiff
  have hprod : d * (d - 1) = 0 := by rw [mul_sub, ← pow_two, hd, mul_one, sub_self]
  have hdFixed : d ^ 1024 = d := by
    rcases mul_eq_zero.mp hprod with h | h
    · simp [h]
    · simp [sub_eq_zero.mp h]
  have hpow : b ^ 1048576 + b ^ 1024 = b ^ 1024 + b := by
    simpa only [d, frobenius_add, ← pow_mul, Nat.reduceMul] using hdFixed
  exact add_right_cancel (hpow.trans (add_comm _ _))

/-- The first defining polynomial has a root in every field of order `2^20`. -/
theorem exists_alpha_root {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hK : Fintype.card K = 2 ^ 20) : ∃ a : K, a ^ 10 = a ^ 3 + 1 := by
  let f : K[X] := X ^ 10 - (X ^ 3 + 1)
  have hlt : (X ^ 3 + 1 : K[X]).degree < (X ^ 10 : K[X]).degree := by
    rw [← C_1, degree_X_pow_add_C (by decide : 0 < (3 : ℕ)), degree_X_pow]
    decide
  have hdeg : f.degree ≠ 0 := by
    change (X ^ 10 - (X ^ 3 + 1) : K[X]).degree ≠ 0
    rw [degree_sub_eq_left_of_degree_lt hlt, degree_X_pow]
    decide
  obtain ⟨x, hx⟩ :=
    exists_root_of_splits (algebraMap K (SplittingField f)) (SplittingField.splits f) hdeg
  have hxAlpha : x ^ 10 = x ^ 3 + 1 := by
    simpa only [f, eval₂_sub, eval₂_add, eval₂_X_pow, eval₂_one, sub_eq_zero] using hx
  have hxFixed := alpha_pow_1024 x hxAlpha
  have hxCard : x ^ Fintype.card K = x := by
    rw [hK, show 2 ^ 20 = (1024 : ℕ) * 1024 by decide, pow_mul, hxFixed, hxFixed]
  obtain ⟨a, ha⟩ := exists_preimage_of_pow_card x hxCard
  refine ⟨a, (algebraMap K (SplittingField f)).injective ?_⟩
  simpa only [map_pow, map_add, map_one, ha] using hxAlpha

/-- Every choice of the first parameter admits the second parameter in the same field. -/
theorem exists_beta_root {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hK : Fintype.card K = 2 ^ 20) (a : K) (ha : a ^ 10 = a ^ 3 + 1) :
    ∃ b : K, b ^ 2 + b = a ^ 7 := by
  let f : K[X] := X ^ 2 + X - C (a ^ 7)
  have hadd : (X ^ 2 + X : K[X]).degree = 2 := by
    rw [degree_add_eq_left_of_degree_lt (by simp [degree_X_pow]), degree_X_pow]
    rfl
  have hlt : (C (a ^ 7)).degree < (X ^ 2 + X : K[X]).degree := by
    rw [hadd]
    exact lt_of_le_of_lt degree_C_le (by decide)
  have hdeg : f.degree ≠ 0 := by
    change (X ^ 2 + X - C (a ^ 7) : K[X]).degree ≠ 0
    rw [degree_sub_eq_left_of_degree_lt hlt, hadd]
    decide
  let i := algebraMap K (SplittingField f)
  obtain ⟨y, hy⟩ := exists_root_of_splits i (SplittingField.splits f) hdeg
  have hyBeta : y ^ 2 + y = (i a) ^ 7 := by
    simpa only [f, eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_C, map_pow, sub_eq_zero] using hy
  have haFixed : (i a) ^ 1024 = i a := by rw [← map_pow, alpha_pow_1024 a ha]
  have hyCard : y ^ Fintype.card K = y := by
    rw [hK]
    exact beta_pow_1048576 _ y haFixed hyBeta
  obtain ⟨b, hb⟩ := exists_preimage_of_pow_card y hyCard
  refine ⟨b, i.injective ?_⟩
  simpa only [map_pow, map_add, show i b = y from hb] using hyBeta

/-- Both defining equations for the six-switch field parameters hold for some pair. -/
theorem exists_six_roots {K : Type*} [Field K] [Fintype K] [CharP K 2]
    (hK : Fintype.card K = 2 ^ 20) : ∃ a b : K, a ^ 10 = a ^ 3 + 1 ∧ b ^ 2 + b = a ^ 7 := by
  obtain ⟨a, ha⟩ := exists_alpha_root hK
  obtain ⟨b, hb⟩ := exists_beta_root hK a ha
  exact ⟨a, b, ha, hb⟩

end Andreev.SixCheck

#print axioms Andreev.SixCheck.alpha_pow_1024
#print axioms Andreev.SixCheck.exists_alpha_root
#print axioms Andreev.SixCheck.exists_beta_root
#print axioms Andreev.SixCheck.exists_six_roots
