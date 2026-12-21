import SixReadout

namespace Andreev.SixCheck

open scoped BigOperators

variable {K : Type*} [Field K] [CharP K 2]

private local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem pow1024_add (x y : K) :
    (x + y) ^ 1024 = x ^ 1024 + y ^ 1024 :=
  add_pow_char_pow K (p := 2) (n := 10) x y

theorem absTr_sum (x : K) :
    absTr x = ∑ i in Finset.range 20, x ^ (2 ^ i) := by
  change tr10 (x ^ 1024 + x) = ∑ i in Finset.range (10 + 10), x ^ (2 ^ i)
  rw [tr10_add, tr10, tr10, Finset.sum_range_add, add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [← pow_mul, pow_add]
  rfl

theorem absTr_add (x y : K) : absTr (x + y) = absTr x + absTr y := by
  unfold absTr
  rw [pow1024_add, add_add_add_comm, tr10_add]

theorem absTr_sq [Fintype K] (card : Fintype.card K = 2 ^ 20) (x : K) :
    absTr (x ^ 2) = absTr x := by
  have hx : x ^ (2 ^ 20) = x := card ▸ FiniteField.pow_card x
  simp only [absTr_sum, ← pow_mul, ← pow_succ' (2 : ℕ)]
  calc
    (∑ i in Finset.range 20, x ^ (2 ^ (i + 1))) =
        (∑ i in Finset.range 19, x ^ (2 ^ (i + 1))) + x := by
      rw [Finset.sum_range_succ _ 19, hx]
    _ = ∑ i in Finset.range 20, x ^ (2 ^ i) := by
      rw [Finset.sum_range_succ' _ 19, pow_zero, pow_one]

theorem absTr_sq_mul [Fintype K] (card : Fintype.card K = 2 ^ 20) (w U : K) :
    absTr (w ^ 2 * U) = tr10 (highPart (w * U ^ (2 ^ 19))) := by
  have hU : (U ^ (2 ^ 19)) ^ 2 = U := by
    rw [← pow_mul, ← pow_succ, ← card, FiniteField.pow_card]
  change absTr (w ^ 2 * U) = absTr (w * U ^ (2 ^ 19))
  rw [← absTr_sq card (w * U ^ (2 ^ 19)), mul_pow, hU]

private theorem highPart_pair (b X Y : K) (hb : b ^ 1024 = b + 1)
    (hX : X ^ 1024 = X) (hY : Y ^ 1024 = Y) :
    highPart (X + b * Y) = Y := by
  rw [highPart, pow1024_add, mul_pow, hb, hX, hY, add_mul, one_mul]
  rw [show X + (b * Y + Y) + (X + b * Y) = (X + X) + (b * Y + b * Y) + Y by
    ac_rfl]
  simp

private theorem lowPart_pair (b X Y : K) (hb : b ^ 1024 = b + 1)
    (hX : X ^ 1024 = X) (hY : Y ^ 1024 = Y) :
    lowPart b (X + b * Y) = X := by
  have hc : (b + 1) ^ 1024 = b := by
    rw [pow1024_add, hb, one_pow, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [lowPart, highPart, mul_pow, hc, pow1024_add, mul_pow, hX, hb, hY]
  rw [show b * (X + (b + 1) * Y) + (b + 1) * (X + b * Y) =
      (b * X + b * X) + (b * ((b + 1) * Y) + b * ((b + 1) * Y)) + X by ring]
  simp

theorem kval_low (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    (x : ℕ) : lowPart b (kval a b x) = fval a (x % 1024) :=
  lowPart_pair b _ _ (beta_pow a b ha hb) (fval_pow a ha _) (fval_pow a ha _)

theorem absTr_basis_low_fixed (a b X Y : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) (hX : X ^ 1024 = X) (hY : Y ^ 1024 = Y)
    (j : ℕ) (hj : j < 10) :
    absTr ((X + b * Y) * basisBit a b j) = tr10 (Y * a ^ j) := by
  have hp : (a ^ j) ^ 1024 = a ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, alpha_pow_1024 a ha]
  rw [basisBit, if_pos hj, add_mul, mul_assoc]
  change tr10 (highPart (X * a ^ j + b * (Y * a ^ j))) = _
  rw [highPart_pair b _ _ (beta_pow a b ha hb) (by rw [mul_pow, hX, hp])
    (by rw [mul_pow, hY, hp])]

theorem absTr_basis_high_fixed (a b X Y : K) (ha : a ^ 10 = a ^ 3 + 1)
    (hb : b ^ 2 + b = a ^ 7) (hX : X ^ 1024 = X) (hY : Y ^ 1024 = Y)
    (j : ℕ) :
    absTr ((X + b * Y) * basisBit a b (10 + j)) = tr10 ((X + Y) * a ^ j) := by
  have hp : (a ^ j) ^ 1024 = a ^ j := by
    rw [← pow_mul, mul_comm, pow_mul, alpha_pow_1024 a ha]
  have hbj : ¬ 10 + j < 10 := by omega
  have hb2 : b ^ 2 = a ^ 7 + b := by
    rw [← hb, add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [basisBit, if_neg hbj, show 10 + j - 10 = j by omega]
  rw [show (X + b * Y) * (b * a ^ j) = (b ^ 2 * Y) * a ^ j + b * (X * a ^ j) by
    ring, hb2]
  rw [show ((a ^ 7 + b) * Y) * a ^ j + b * (X * a ^ j) =
      (a ^ 7 * Y) * a ^ j + b * ((X + Y) * a ^ j) by ring]
  change tr10 (highPart ((a ^ 7 * Y) * a ^ j + b * ((X + Y) * a ^ j))) = _
  rw [highPart_pair b _ _ (beta_pow a b ha hb)]
  · rw [mul_pow, mul_pow, hp, hY, ← pow_mul, mul_comm 7, pow_mul, alpha_pow_1024 a ha]
  · rw [mul_pow, pow1024_add, hX, hY, hp]

theorem absTr_basis_low (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    (x y j : ℕ) (hj : j < 10) :
    absTr ((fval a x + b * fval a y) * basisBit a b j) = tr10 (fval a y * a ^ j) :=
  absTr_basis_low_fixed a b _ _ ha hb (fval_pow a ha x) (fval_pow a ha y) j hj

theorem absTr_basis_high (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    (x y j : ℕ) :
    absTr ((fval a x + b * fval a y) * basisBit a b (10 + j)) =
      tr10 ((fval a x + fval a y) * a ^ j) :=
  absTr_basis_high_fixed a b _ _ ha hb (fval_pow a ha x) (fval_pow a ha y) j

end Andreev.SixCheck

#print axioms Andreev.SixCheck.absTr_sum
#print axioms Andreev.SixCheck.absTr_add
#print axioms Andreev.SixCheck.absTr_sq
#print axioms Andreev.SixCheck.absTr_sq_mul
#print axioms Andreev.SixCheck.kval_low
#print axioms Andreev.SixCheck.absTr_basis_low_fixed
#print axioms Andreev.SixCheck.absTr_basis_high_fixed
#print axioms Andreev.SixCheck.absTr_basis_low
#print axioms Andreev.SixCheck.absTr_basis_high
