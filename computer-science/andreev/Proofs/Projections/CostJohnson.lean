import RealBound

namespace Andreev.Cost
open DG285 DG285.Plane

private theorem cap_log_iff {q k : ℕ} (hq : 2 ≤ q) :
    strictCap q k ↔ 4 * (k : ℝ)^2 * Real.logb 2 q < (q : ℝ) := by
  have hq' : 0 < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
  have htwo : (0 : ℝ) < 2 := by norm_num
  have hb : (1 : ℝ) < 2 := by norm_num
  have hcast : strictCap q k ↔ (q : ℝ) ^ (4 * k^2) < (2 : ℝ)^q := by
    unfold strictCap
    norm_cast
  rw [hcast, ← Real.logb_lt_logb_iff hb (pow_pos hq' _) (pow_pos htwo _),
    Real.logb_pow hq', Real.logb_pow htwo, Real.logb_self_eq_one hb, mul_one]
  push_cast
  norm_num

theorem johnson_test {q k : ℕ} (hq : 2 ≤ q) :
    k ≤ johnson q ↔ 4 * (k : ℝ)^2 * Real.logb 2 q < (q : ℝ) := by
  have hq' : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
  have hlog := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hq'
  have hmax := maximal hq
  constructor
  · intro hk
    have hk' : (k : ℝ) ≤ (johnson q : ℝ) := by exact_mod_cast hk
    have hbound : 4 * (k : ℝ)^2 * Real.logb 2 q ≤
        4 * (johnson q : ℝ)^2 * Real.logb 2 q := by gcongr
    exact hbound.trans_lt ((cap_log_iff hq).mp hmax.1)
  · intro hk
    exact hmax.2 k ((cap_log_iff hq).mpr hk)

private theorem fourth_power_lt_two_pow {q : ℕ} (hq : 32 ≤ q) :
    q^4 < 2^q := by
  induction q, hq using Nat.le_induction with
  | base => decide
  | succ q hq ih =>
    have hstep : (q + 1)^4 ≤ 2 * q^4 := by
      have hscale : 8 * (q + 1) ≤ 9 * q := by omega
      refine Nat.le_of_mul_le_mul_left ?_ (by decide : 0 < 8^4)
      calc
        8^4 * (q + 1)^4 = (8 * (q + 1))^4 := by rw [mul_pow]
        _ ≤ (9 * q)^4 := Nat.pow_le_pow_left hscale _
        _ = 9^4 * q^4 := by rw [mul_pow]
        _ ≤ 8^4 * (2 * q^4) := by
          rw [← Nat.mul_assoc]
          exact Nat.mul_le_mul_right _ (by decide)
    calc
      (q + 1)^4 ≤ 2 * q^4 := hstep
      _ < 2 * 2^q := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ = 2^(q + 1) := by rw [pow_succ, Nat.mul_comm]

theorem johnson_pos {q : ℕ} (hq : 32 ≤ q) : 1 ≤ johnson q := by
  exact (maximal (by omega : 2 ≤ q)).2 1 (by
    change q ^ (4 * 1^2) < 2^q
    exact fourth_power_lt_two_pow hq)

#print axioms Andreev.Cost.johnson_test
#print axioms Andreev.Cost.johnson_pos
end Andreev.Cost
