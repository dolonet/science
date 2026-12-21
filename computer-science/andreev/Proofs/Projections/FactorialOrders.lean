import DegreeWindow

namespace Andreev.Cuts

/-- The factorial exponents yield arbitrarily large gaps between consecutive orders. -/
theorem factorial_orders (p : ℕ) (hp : 1 < p) (A : ℝ) (ha : 1 < A) (N : ℕ) :
    ∃ j : ℕ, N ≤ p ^ j.factorial ∧
      (((p ^ j.factorial + 1 : ℕ) : ℝ) ^ A < ((p ^ ((j + 1).factorial) : ℕ) : ℝ)) ∧
      ∀ i : ℕ, p ^ j.factorial < p ^ i.factorial → p ^ ((j + 1).factorial) ≤ p ^ i.factorial := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2 * A)
  let j := max N m
  have hmj : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast (le_max_right N m)
  have hExp : 2 * A < ((j + 1 : ℕ) : ℝ) := by
    rw [Nat.cast_succ]
    linarith
  have hSize : N ≤ p ^ j.factorial :=
    (le_max_left N m).trans ((Nat.self_le_factorial j).trans (Nat.lt_pow_self hp _).le)
  let q : ℝ := ((p ^ j.factorial : ℕ) : ℝ)
  have hqTwo : 2 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.one_lt_pow (Nat.factorial_ne_zero j) hp : 2 ≤ p ^ j.factorial)
  have hq : 1 < q := by linarith
  have hGap : q + 1 ≤ q ^ 2 := calc
    q + 1 ≤ q + q := by linarith
    _ = 2 * q := by ring
    _ ≤ q ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right hqTwo (by linarith)
  refine ⟨j, hSize, ?_, ?_⟩
  · rw [Nat.cast_add, Nat.cast_one, Nat.factorial_succ, Nat.mul_comm, pow_mul, Nat.cast_pow (p ^ j.factorial) (j + 1)]
    change (q + 1) ^ A < q ^ (j + 1)
    calc
      (q + 1) ^ A ≤ (q ^ (2 : ℝ)) ^ A := by
        rw [Real.rpow_two]
        exact Real.rpow_le_rpow (by linarith) hGap (by linarith)
      _ = q ^ (2 * A) := (Real.rpow_mul (by linarith) _ _).symm
      _ < q ^ (j + 1) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt hq hExp
  · intro i hi
    have hji : j < i := by
      by_contra! h
      exact (not_le_of_gt hi) ((Nat.pow_le_pow_iff_right hp).2 (Nat.factorial_le h))
    exact (Nat.pow_le_pow_iff_right hp).2 (Nat.factorial_le (Nat.succ_le_of_lt hji))

end Andreev.Cuts

#print axioms Andreev.Cuts.factorial_orders
