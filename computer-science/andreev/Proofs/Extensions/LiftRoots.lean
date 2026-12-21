import FixedRoom

namespace Andreev.Nonprime

noncomputable def root (d q : ℕ) : ℝ := (q : ℝ) ^ ((1 : ℝ) / d)

variable {q d e : ℕ}

theorem root_nonneg (d q : ℕ) : 0 ≤ root d q :=
  Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem root_pow (q : ℕ) (hd : d ≠ 0) : (root d q)^d = (q : ℝ) := by
  simpa only [root,one_div] using Real.rpow_inv_natCast_pow (Nat.cast_nonneg q) hd

theorem root_le (hq : 1 ≤ q) (he : 0 < e) (h : e ≤ d) : root d q ≤ root e q := by
  apply Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hq : (1 : ℝ) ≤ q)
  exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h)

theorem one_le_root (d : ℕ) (hq : 1 ≤ q) : 1 ≤ root d q :=
  Real.one_le_rpow (by exact_mod_cast hq) (by positivity)

theorem third_le_sqrt (hq : 1 ≤ q) : root 3 q ≤ Real.sqrt q := by
  rw [Real.sqrt_eq_rpow]
  simpa only [root, Nat.cast_ofNat] using root_le (d := 3) (e := 2) hq (by decide) (by decide)

theorem sixth_square (q : ℕ) : (root 6 q)^2 = root 3 q := by
  unfold root
  rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
  norm_num

theorem root_of_power (q : ℕ) (hd : d ≠ 0) : root d (q^d) = (q : ℝ) := by
  unfold root
  rw [Nat.cast_pow, ← Real.rpow_natCast_mul (Nat.cast_nonneg _),
    one_div, mul_inv_cancel (by exact_mod_cast hd), Real.rpow_one]

#print axioms root_pow
#print axioms root_le
#print axioms one_le_root
#print axioms third_le_sqrt
#print axioms sixth_square
#print axioms root_of_power

end Andreev.Nonprime
