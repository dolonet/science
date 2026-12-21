import PaperRoom

namespace Andreev.Routing

private theorem twelfth_power_le_two_pow (k : ℕ) (hk : 512 ≤ k) :
    (k + 1)^12 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    have hstep : 32 * (k + 1 + 1) ≤ 33 * (k + 1) := by omega
    have hscale : 32^12 * (k + 1 + 1)^12 ≤ 33^12 * (k + 1)^12 := by
      simpa only [mul_pow] using Nat.pow_le_pow_left hstep 12
    apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 32^12)
    calc
      32^12 * (k + 1 + 1)^12 ≤ 33^12 * (k + 1)^12 := hscale
      _ ≤ (32^12 * 2) * (k + 1)^12 := Nat.mul_le_mul_right _ (by decide)
      _ ≤ (32^12 * 2) * 2^k := Nat.mul_le_mul_left _ ih
      _ = 32^12 * 2^(k + 1) := by rw [pow_succ 2 k]; ac_rfl

private theorem logb_twelfth_le {q : ℕ} (hq : 2^512 ≤ q) :
    (Real.logb 2 q)^12 ≤ (q : ℝ) := by
  have hqOne : (1 : ℝ) < q := by exact_mod_cast (show 1 < q by omega)
  have hlogPos := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hqOne
  let L := Nat.log 2 q + 1
  have hlt : q < 2^L := Nat.lt_pow_succ_log_self (by decide) q
  have hltReal : (q : ℝ) < (2 : ℝ)^L := by exact_mod_cast hlt
  have hlogLt : Real.logb 2 q < (L : ℝ) := by
    refine (Real.logb_lt_iff_lt_rpow (by norm_num) (lt_trans zero_lt_one hqOne)).2 ?_
    rwa [Real.rpow_natCast]
  have hL : L^12 ≤ q :=
    (twelfth_power_le_two_pow _ (Nat.le_log_of_pow_le (by decide) hq)).trans
      (Nat.pow_log_le_self _ (by omega))
  exact (pow_le_pow_left hlogPos.le hlogLt.le 12).trans (by exact_mod_cast hL)

/-- A large enough prescribed field makes the concrete logarithmic budget fit. -/
theorem log_growth {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (h : (2 : ℝ)^128 * (s : ℝ)^2 * (Real.logb 2 s)^3 ≤ (q : ℝ)) :
    16 * (48504000000 : ℝ)^2 * (s : ℝ)^2 * (Real.logb 2 q)^3 < (q : ℝ) := by
  let A : ℝ := 16 * (48504000000 : ℝ)^2
  let S := Real.logb 2 s
  let R := Real.logb 2 q
  change A * (s : ℝ)^2 * R^3 < (q : ℝ)
  change (2 : ℝ)^128 * (s : ℝ)^2 * S^3 ≤ (q : ℝ) at h
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hsReal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hsPos : (0 : ℝ) < s := (by norm_num : (0 : ℝ) < 2).trans_le hsReal
  have hqPos : (0 : ℝ) < q := (by norm_num : (0 : ℝ) < 2).trans_le hqReal
  have hS : 1 ≤ S := by
    change 1 ≤ Real.logb 2 s
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) hsReal
  have hRPos : 0 < R := Real.logb_pos hbase (hbase.trans_le hqReal)
  by_cases hratio : R ≤ 512 * S
  · have hsmall : A * 512^3 < (2 : ℝ)^128 := by
      dsimp [A]
      exact_mod_cast (show 16 * 48504000000^2 * 512^3 < (2 : ℕ)^128 by decide)
    calc
      A * (s : ℝ)^2 * R^3 ≤ A * (s : ℝ)^2 * (512 * S)^3 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left hRPos.le hratio 3) (by positivity)
      _ = (A * 512^3) * ((s : ℝ)^2 * S^3) := by ring
      _ < (2 : ℝ)^128 * ((s : ℝ)^2 * S^3) := mul_lt_mul_of_pos_right hsmall (by positivity)
      _ ≤ (q : ℝ) := by simpa only [mul_assoc] using h
  · have hratio' : 512 * S < R := lt_of_not_ge hratio
    have hpow : (s : ℝ)^8 ≤ (q : ℝ) := by
      refine (Real.logb_le_logb hbase (pow_pos hsPos _) hqPos).1 ?_
      rw [Real.logb_pow hsPos]
      change (8 : ℝ) * S ≤ R
      linarith only [hS, hratio']
    have hlarge : (2 : ℝ)^512 ≤ (q : ℝ) := by
      refine (Real.logb_le_logb hbase (pow_pos (by norm_num) _) hqPos).1 ?_
      rw [Real.logb_pow (by norm_num), Real.logb_self_eq_one hbase]
      change (512 : ℝ) * 1 ≤ R
      linarith only [hS, hratio']
    have hlog : R^12 ≤ (q : ℝ) := logb_twelfth_le (by exact_mod_cast hlarge)
    have hA : A^4 < (q : ℝ) := by
      refine lt_of_lt_of_le ?_ hlarge
      dsimp [A]
      exact_mod_cast (show (16 * 48504000000^2)^4 < (2 : ℕ)^512 by decide)
    apply lt_of_pow_lt_pow_left 4 hqPos.le
    calc
      (A * (s : ℝ)^2 * R^3)^4 = A^4 * ((s : ℝ)^8 * R^12) := by
        simp only [mul_pow, ← pow_mul, mul_assoc]
      _ ≤ A^4 * ((q : ℝ) * q) :=
        mul_le_mul_of_nonneg_left (mul_le_mul hpow hlog (by positivity) hqPos.le) (by positivity)
      _ < (q : ℝ) * ((q : ℝ) * q) := mul_lt_mul_of_pos_right hA (by positivity)
      _ ≤ (q : ℝ)^4 := by
        have hqOne : (1 : ℝ) ≤ q := (by norm_num : (1 : ℝ) ≤ 2).trans hqReal
        rw [show (q : ℝ) * ((q : ℝ) * q) = (q : ℝ)^3 by ring]
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hqOne

#print axioms log_growth

end Andreev.Routing
