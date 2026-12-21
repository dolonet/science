import PackedRank

namespace Andreev.SixCheck

theorem packedRow_eq (w M i : ℕ) :
    packedRow w M i = M / (2 ^ w) ^ i % (2 ^ w) := by
  simp only [packedRow, packedLowMask, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq,
    Nat.one_mul, Nat.and_pow_two_is_mod, Nat.pow_mul]

theorem packedRow_lt (w M i : ℕ) : packedRow w M i < 2 ^ w := by
  rw [packedRow_eq]
  exact Nat.mod_lt _ (Nat.two_pow_pos _)

private theorem packedRow_succ (w M i : ℕ) :
    packedRow w M (i + 1) = packedRow w (M / 2 ^ w) i := by
  simp only [packedRow_eq, Nat.div_div_eq_div_mul, Nat.pow_succ']

/-- Multiplying a packed mask by a single row does not carry between rows. -/
theorem packedRow_product {w M x : ℕ} (hw : 0 < w) (hx : x < 2 ^ w)
    (hm : ∀ i, packedRow w M i ≤ 1) (i : ℕ) :
    packedRow w (M * x) i = packedRow w M i * x := by
  have basePos : 0 < 2 ^ w := Nat.zero_lt_one.trans (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  have digits (N : ℕ) (hN : packedRow w N 0 ≤ 1) :
      (N * x) % 2 ^ w = (N % 2 ^ w) * x ∧
        (N * x) / 2 ^ w = (N / 2 ^ w) * x := by
    have split : N * x = (N % 2 ^ w) * x + 2 ^ w * ((N / 2 ^ w) * x) := by
      calc
        N * x = (N % 2 ^ w + 2 ^ w * (N / 2 ^ w)) * x :=
          congrArg (· * x) (Nat.mod_add_div N (2 ^ w)).symm
        _ = _ := by rw [Nat.add_mul, Nat.mul_assoc]
    have low : (N % 2 ^ w) * x < 2 ^ w := by
      have h : N % 2 ^ w ≤ 1 := by
        simpa only [packedRow_eq, Nat.pow_zero, Nat.div_one] using hN
      exact (Nat.mul_le_mul_right x h).trans_lt (by rwa [Nat.one_mul])
    constructor
    · rw [split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt low]
    · rw [split, Nat.add_mul_div_left _ _ basePos, Nat.div_eq_of_lt low, Nat.zero_add]
  induction i generalizing M with
  | zero =>
    simpa only [packedRow_eq, Nat.pow_zero, Nat.div_one] using (digits M (hm 0)).1
  | succ i ih =>
    rw [packedRow_succ, packedRow_succ w M, (digits M (hm 0)).2]
    exact ih fun j => by simpa only [packedRow_succ] using hm (j + 1)

#print axioms Andreev.SixCheck.packedRow_eq
#print axioms Andreev.SixCheck.packedRow_lt
#print axioms Andreev.SixCheck.packedRow_product

end Andreev.SixCheck
