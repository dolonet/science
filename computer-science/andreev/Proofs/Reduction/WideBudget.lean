import PaperRoom

namespace Andreev.Bit

private theorem one_le_logb_two {q : ℕ} (hq : 2 ≤ q) :
    1 ≤ Real.logb 2 q := by
  rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hq)

theorem wide_cutoff {s q k : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (room : (48504000000 : ℝ) * s * Real.logb 2 q ≤ min (k : ℝ) (Real.sqrt q)) :
    (48504000000 : ℝ) * s * Real.logb 2 q ≤
      min ((min k (q / 3) : ℕ) : ℝ) (Real.sqrt q) := by
  have hsReal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hroom := le_min_iff.mp room
  have hroot : 4 ≤ Real.sqrt q := calc
    (4 : ℝ) ≤ (48504000000 : ℝ) * s * Real.logb 2 q := by
      exact le_trans (by linarith only [hsReal]) (le_mul_of_one_le_right (by positivity) (one_le_logb_two hq))
    _ ≤ Real.sqrt q := hroom.2
  have hfloor : Real.sqrt q ≤ ((q / 3 : ℕ) : ℝ) := by
    have hremNat : q ≤ 3 * (q / 3) + 2 := by omega
    have hrem : (q : ℝ) ≤ 3 * ((q / 3 : ℕ) : ℝ) + 2 := by exact_mod_cast hremNat
    have hsq := Real.sq_sqrt (show (0 : ℝ) ≤ q by positivity)
    have hprod := mul_nonneg (sub_nonneg.mpr hroot) (Real.sqrt_nonneg (q : ℝ))
    nlinarith only [hroot, hrem, hsq, hprod]
  rw [Nat.cast_min]
  exact le_min (le_min hroom.1 (hroom.2.trans hfloor)) hroom.2

theorem wide_budget {s q k : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (room : (48504000000 : ℝ) * s * Real.logb 2 q ≤ min (k : ℝ) (Real.sqrt q))
    (gap : (48504000000 : ℝ) * s * Real.logb 2 q * Real.logb 2 q ≤ (q : ℝ) - k) :
    (48504000000 : ℝ) * s * Real.logb 2 q ≤ min ((min k (q / 3) : ℕ) : ℝ) (Real.sqrt q) ∧
    12126000000 * (s + 1) * (Nat.log 2 q + 1) * Nat.log 2 q + k ≤ q := by
  refine ⟨wide_cutoff hs hq room, ?_⟩
  have hqPos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have hlog : (Nat.log 2 q : ℝ) ≤ Real.logb 2 q := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) hqPos, Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (show q ≠ 0 by omega)
  have hlogNonneg : 0 ≤ Real.logb 2 q := (by norm_num : (0 : ℝ) ≤ 1).trans (one_le_logb_two hq)
  have hlogSucc : (Nat.log 2 q : ℝ) + 1 ≤ 2 * Real.logb 2 q := by
    linarith [one_le_logb_two hq]
  have hsSucc : (s : ℝ) + 1 ≤ 2 * s := by
    exact_mod_cast (show s + 1 ≤ 2 * s by omega)
  have hbudget :
      (12126000000 : ℝ) * ((s : ℝ) + 1) * ((Nat.log 2 q : ℝ) + 1) * Nat.log 2 q ≤
        (48504000000 : ℝ) * s * Real.logb 2 q * Real.logb 2 q := calc
    _ ≤ (12126000000 : ℝ) * (2 * s) * (2 * Real.logb 2 q) * Real.logb 2 q :=
      mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hsSucc (by positivity))
        hlogSucc (by positivity) (by positivity)) hlog (by positivity) (by positivity)
    _ = _ := by ring
  exact_mod_cast (show (12126000000 : ℝ) * ((s : ℝ) + 1) *
      ((Nat.log 2 q : ℝ) + 1) * Nat.log 2 q + k ≤ q from
    (le_sub_iff_add_le.mp (hbudget.trans gap)))

end Andreev.Bit

#print axioms Andreev.Bit.wide_cutoff
#print axioms Andreev.Bit.wide_budget
