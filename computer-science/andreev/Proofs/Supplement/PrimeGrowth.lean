import VNPIndices
import CostLog

namespace Andreev.Cost

private theorem nth_prime_nat_bound {i : ℕ} (hi : 1 ≤ i) :
    Nat.nth Nat.Prime i ≤ 16 * i * (Nat.log 2 i + 1) := by
  let L := Nat.log 2 i + 1
  let n := 8 * i * L
  have hL : 1 ≤ L := by simp [L]
  have hn : 4 ≤ n := by
    have h := Nat.mul_le_mul (Nat.mul_le_mul_left 8 hi) hL
    dsimp [n]
    omega
  by_contra! h
  have hp : 2 * n + 1 ≤ Nat.nth Nat.Prime i := by
    change 16 * i * L < Nat.nth Nat.Prime i at h
    simpa [n, ← mul_assoc] using h
  have hc := Nat.monotone_primeCounting' hp
  rw [Nat.primeCounting'_nth_eq] at hc
  have hiL : i ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i).le
  have hbase : 2 * n ≤ 2 ^ (4 + 2 * L) := by
    calc
      2 * n = 16 * (i * L) := by dsimp [n]; ring
      _ ≤ 16 * (2 ^ L * 2 ^ L) :=
        Nat.mul_le_mul_left 16 (Nat.mul_le_mul hiL (DG29.le_two_pow_self L))
      _ = 2 ^ (4 + 2 * L) := by rw [pow_add 2 4 (2 * L), two_mul L, pow_add 2 L L]; rfl
  have he : (4 + 2 * L) * (i + 1) ≤ 2 * n := by
    calc
      _ ≤ (6 * L) * (2 * i) := Nat.mul_le_mul (by omega) (by omega)
      _ = 12 * i * L := by ring
      _ ≤ 16 * i * L := Nat.mul_le_mul_right L (Nat.mul_le_mul_right i (by decide))
      _ = 2 * n := by dsimp [n]; ring
  -- At most i primes up to 2n would force a central-binomial upper bound.
  have hupper : n * n.centralBinom ≤ 4 ^ n := by
    calc
      _ ≤ (2 * n) * (2 * n) ^ i :=
        Nat.mul_le_mul (by omega) ((DG29.NW.central_bound (by omega : 0 < n)).trans
          (Nat.pow_le_pow_right (by omega) hc))
      _ = (2 * n) ^ (i + 1) := (pow_succ' _ _).symm
      _ ≤ (2 ^ (4 + 2 * L)) ^ (i + 1) := Nat.pow_le_pow_left hbase _
      _ ≤ (2 ^ 2) ^ n := by
        rw [← pow_mul, ← pow_mul]
        exact Nat.pow_le_pow_right (by decide) he
      _ = 4 ^ n := rfl
  exact (not_lt.mpr hupper) (Nat.four_pow_lt_mul_centralBinom n hn)

/-- For zero-based prime indexing, the bound applies at every positive index. -/
theorem nth_prime_log_bound {i : ℕ} (hi : 1 ≤ i) :
    (Nat.nth Nat.Prime i : ℝ) ≤ 16 * (i : ℝ) * Real.logb 2 (2 * i) := by
  have hpow : (2 : ℝ) ^ (Nat.log 2 i + 1) ≤ 2 * (i : ℝ) := by
    exact_mod_cast
      (calc
        2 ^ (Nat.log 2 i + 1) = 2 * 2 ^ Nat.log 2 i := pow_succ' _ _
        _ ≤ 2 * i := Nat.mul_le_mul_left 2 (Nat.pow_log_le_self 2 (by omega)))
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (by positivity) hpow
  rw [Real.logb_pow (by norm_num : (0 : ℝ) < 2),
    Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one] at hlog
  have hnat : (Nat.nth Nat.Prime i : ℝ) ≤ 16 * (i : ℝ) * (↑(Nat.log 2 i + 1) : ℝ) := by
    exact_mod_cast nth_prime_nat_bound hi
  exact hnat.trans (mul_le_mul_of_nonneg_left hlog (by positivity))

end Andreev.Cost

#print axioms Andreev.Cost.nth_prime_log_bound
