import TenSize
import LogMargin

namespace Andreev.Nonprime

private theorem tenScale_le (q : ℕ) (hq : 3 ≤ q) :
    tenScale q ≤ 6 * (q : ℝ)^(3/10 : ℝ) * (Real.logb 2 q)^2 := by
  let x : ℝ := q
  let t : ℝ := (tenSize q : ℝ) + 2
  have hx3 : 3 ≤ x := by
    change (3 : ℝ) ≤ (q : ℝ)
    exact_mod_cast hq
  have hx1 : 1 ≤ x := by linarith
  have hx : 0 < x := by linarith
  have ht1 : 1 ≤ t := by
    dsimp [t]
    linarith [Nat.cast_nonneg (α := ℝ) (tenSize q)]
  have ht : 0 < t := zero_lt_one.trans_le ht1
  have hfloor : (tenSize q : ℝ) ≤ x^(3/10 : ℝ) :=
    Nat.floor_le (Real.rpow_nonneg hx.le _)
  have hxp1 : 1 ≤ x^(3/10 : ℝ) := Real.one_le_rpow hx1 (by norm_num)
  have hxp : x^(3/10 : ℝ) ≤ x := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num : (3/10 : ℝ) ≤ 1))
  have ht3 : t ≤ 3 * x^(3/10 : ℝ) := by dsimp [t]; linarith
  have htSq : t ≤ x^2 :=
    ht3.trans ((mul_le_mul_of_nonneg_left hxp (by norm_num)).trans
      (by simpa only [pow_two] using (mul_le_mul_of_nonneg_right hx3 hx.le)))
  have hlog : Real.logb 2 t ≤ 2 * Real.logb 2 x := by
    have h := (Real.logb_le_logb (by norm_num : (1 : ℝ) < 2)
      ht (sq_pos_of_pos hx)).mpr htSq
    simpa only [Real.logb_pow hx, Nat.cast_ofNat] using h
  have hlogt := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) ht1
  have hlogx := Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hx1
  calc
    tenScale q = t * Real.logb 2 t * Real.logb 2 x := rfl
    _ ≤ (3 * x^(3/10 : ℝ) * (2 * Real.logb 2 x)) * Real.logb 2 x :=
      mul_le_mul_of_nonneg_right (mul_le_mul ht3 hlog hlogt (by positivity)) hlogx
    _ = _ := by ring

/-- The power saving absorbs any fixed positive coefficient of the logarithm squared. -/
theorem eventually_ten_log_bound {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      (q : ℝ)^(19/30 : ℝ) * (Real.logb 2 q)^2 ≤ (q : ℝ)^(2/3 : ℝ) / C := by
  obtain ⟨A, hA⟩ := Andreev.Network.log_margin (r := 1/180) (by norm_num)
  obtain ⟨B, hB⟩ := exists_nat_gt (C ^ ((1/60 : ℝ)⁻¹))
  refine ⟨max 1 (max A B), ?_⟩
  intro q hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (le_max_left 1 (max A B)).trans hq
  have hq0 : (0 : ℝ) < q := zero_lt_one.trans_le hq1
  have hqAB := (le_max_right 1 (max A B)).trans hq
  have hqB : (B : ℝ) ≤ q := by exact_mod_cast (le_max_right A B).trans hqAB
  have hCq : C ≤ (q : ℝ)^(1/60 : ℝ) := by
    calc
      C = (C ^ ((1/60 : ℝ)⁻¹))^(1/60 : ℝ) :=
        (Real.rpow_inv_rpow hC.le (by norm_num)).symm
      _ ≤ (q : ℝ)^(1/60 : ℝ) :=
        Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) (hB.le.trans hqB) (by norm_num)
  have hlog := hA q ((le_max_left A B).trans hqAB)
  rw [show (3 * (1/180) : ℝ) = 1/60 by norm_num] at hlog
  have hlogq : (Real.logb 2 q)^2 ≤ (q : ℝ)^(1/60 : ℝ) := by
    linarith [sq_nonneg (Real.logb 2 q)]
  apply (le_div_iff hC).mpr
  calc
    (q : ℝ)^(19/30 : ℝ) * (Real.logb 2 q)^2 * C
        ≤ (q : ℝ)^(19/30 : ℝ) * (q : ℝ)^(1/60 : ℝ) * (q : ℝ)^(1/60 : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hlogq (by positivity)) hCq
        hC.le (by positivity)
    _ = (q : ℝ)^(2/3 : ℝ) := by rw [← Real.rpow_add hq0, ← Real.rpow_add hq0]; norm_num

/-- The size and gap conditions for the example hold uniformly beyond one cutoff. -/
theorem eventually_ten_demand {C : ℝ} (hC : 0 < C) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      C * tenScale q * root 3 q ≤ (q : ℝ)^(2/3 : ℝ) ∧ C * tenScale q ≤ root 3 q := by
  obtain ⟨N, hN⟩ := eventually_ten_log_bound (C := 6 * C) (by positivity)
  refine ⟨max 3 N, ?_⟩
  intro q hq
  have hq3 := (le_max_left 3 N).trans hq
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hroot : root 3 q = (q : ℝ)^(1/3 : ℝ) := by norm_num [root]
  have hrootPos : 0 < root 3 q := Real.rpow_pos_of_pos hq0 _
  have hlog := (le_div_iff (by positivity : 0 < 6 * C)).mp (hN q ((le_max_right 3 N).trans hq))
  have hgap : C * tenScale q * root 3 q ≤ (q : ℝ)^(2/3 : ℝ) := calc
    _ ≤ C * (6 * (q : ℝ)^(3/10 : ℝ) * (Real.logb 2 q)^2) * root 3 q :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (tenScale_le q hq3) hC.le)
        hrootPos.le
    _ = (q : ℝ)^(19/30 : ℝ) * (Real.logb 2 q)^2 * (6 * C) := by
      rw [hroot, show (19/30 : ℝ) = 3/10 + 1/3 by norm_num, Real.rpow_add hq0]
      ring
    _ ≤ _ := hlog
  refine ⟨hgap, le_of_mul_le_mul_right ?_ hrootPos⟩
  rwa [hroot, ← Real.rpow_add hq0, show (1/3 + 1/3 : ℝ) = 2/3 by norm_num]

end Andreev.Nonprime

#print axioms Andreev.Nonprime.eventually_ten_log_bound
#print axioms Andreev.Nonprime.eventually_ten_demand
