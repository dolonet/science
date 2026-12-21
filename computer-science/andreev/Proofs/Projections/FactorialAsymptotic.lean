import FactorialTail
import LogMargin

namespace Andreev.Direct

theorem factorial_asymptotic {δ : ℝ} (hd : 0 < δ) (small : δ ≤ 1/4) :
    ∃ N : ℕ, ∀ m : ℕ, N ≤ m →
      (1 - δ) * (m : ℝ) * Real.logb 2 m ≤ Real.logb 2 (m - 1).factorial := by
  let r := δ / 2
  have hr : 0 < r := by dsimp [r]; linarith
  have hrSmall : r ≤ 1 := by dsimp [r]; linarith
  let c : ℝ := 2 / r
  have hc : 0 < c := div_pos (by norm_num) hr
  have hcOne : 1 ≤ c := (le_div_iff hr).2 (by linarith)
  obtain ⟨N, hN⟩ := exists_nat_gt (max c (c ^ r⁻¹))
  refine ⟨N, ?_⟩
  intro m hm
  have hmN : (N : ℝ) ≤ m := by exact_mod_cast hm
  have hmLarge := hN.le.trans hmN
  have hmC := (le_max_left c (c ^ r⁻¹)).trans hmLarge
  have hmOne := hcOne.trans hmC
  have hmPos : 0 < (m : ℝ) := zero_lt_one.trans_le hmOne
  have hmPow : c ≤ (m : ℝ) ^ r := by
    calc
      c = (c ^ r⁻¹) ^ r := (Real.rpow_inv_rpow hc.le hr.ne').symm
      _ ≤ (m : ℝ) ^ r := Real.rpow_le_rpow (Real.rpow_nonneg hc.le _)
        ((le_max_right c (c ^ r⁻¹)).trans hmLarge) hr.le
  let x := (m : ℝ) ^ (1 - r)
  have hx : 0 < x := Real.rpow_pos_of_pos hmPos _
  have hxBound : x ≤ (m : ℝ) * r / 2 := by
    calc
      x = (m : ℝ) / (m : ℝ) ^ r := by
        dsimp [x]
        rw [Real.rpow_sub hmPos, Real.rpow_one]
      _ ≤ (m : ℝ) / c := div_le_div_of_nonneg_left hmPos.le hc hmPow
      _ = (m : ℝ) * r / 2 := div_div_eq_mul_div (m : ℝ) 2 r
  have hOneBound : 1 ≤ (m : ℝ) * r / 2 := by
    have := (div_le_iff hr).1 hmC
    linarith
  let t := ⌈x⌉₊
  have hxt : x ≤ (t : ℝ) := Nat.le_ceil x
  have htPos : 0 < (t : ℝ) := hx.trans_le hxt
  have htUpper : (t : ℝ) ≤ (m : ℝ) * r := by
    have htCeil : (t : ℝ) < x + 1 := Nat.ceil_lt_add_one hx.le
    linarith
  have htOne : 1 ≤ t := by exact_mod_cast htPos
  have htLe : t ≤ m := by
    exact_mod_cast htUpper.trans (mul_le_of_le_one_right hmPos.le hrSmall)
  have hlog : 0 ≤ Real.logb 2 m := Real.logb_nonneg (by norm_num) hmOne
  have hlogLower : (1 - r) * Real.logb 2 m ≤ Real.logb 2 t := by
    calc
      (1 - r) * Real.logb 2 m = Real.logb 2 x :=
        (Real.logb_rpow_eq_mul_logb_of_pos hmPos).symm
      _ ≤ Real.logb 2 t := Real.logb_le_logb_of_le (by norm_num) hx hxt
  have htailLower : (1 - r) * (m : ℝ) ≤ (m : ℝ) - t := by linarith
  have hcoefficient : 1 - δ ≤ (1 - r) ^ 2 := by
    dsimp [r]
    nlinarith [sq_nonneg δ]
  calc
    (1 - δ) * (m : ℝ) * Real.logb 2 m ≤ (1 - r) ^ 2 * m * Real.logb 2 m :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoefficient hmPos.le) hlog
    _ = ((1 - r) * (m : ℝ)) * ((1 - r) * Real.logb 2 m) := by ring
    _ ≤ ((m : ℝ) - t) * Real.logb 2 t :=
      mul_le_mul htailLower hlogLower
        (mul_nonneg (sub_nonneg.mpr hrSmall) hlog)
        (sub_nonneg.mpr (by exact_mod_cast htLe))
    _ ≤ Real.logb 2 (m - 1).factorial := factorial_log m t htOne htLe

#print axioms Andreev.Direct.factorial_asymptotic

end Andreev.Direct
