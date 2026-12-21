import PaperRoom

namespace Andreev.Routing

/-- The strict logarithmic margin absorbs rounding up the real routing budget. -/
theorem johnson_ceil {s q : ℕ} (hs : 2 ≤ s) (hq : 2 ≤ q)
    (h : 16 * (48504000000 : ℝ)^2 * (s : ℝ)^2 * (Real.logb 2 q)^3 < (q : ℝ)) :
    (48504000000 : ℝ) * s * Real.logb 2 q ≤
      min (DG285.Plane.johnson q : ℝ) (Real.sqrt q) ∧ DG285.Plane.johnson q ≤ q / 3 := by
  let L := Real.logb 2 q
  let x : ℝ := 48504000000 * s * L
  let d := Nat.ceil x
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hsReal : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hL : 1 ≤ L := by
    change 1 ≤ Real.logb 2 q
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) hqReal
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hx : 1 ≤ x := calc
    1 ≤ (48504000000 : ℝ) * 2 * 1 := by norm_num
    _ ≤ x := by dsimp [x]; gcongr
  have hd : (d : ℝ) ≤ 2 * x := by
    have hceil := Nat.ceil_lt_add_one (zero_le_one.trans hx)
    change (d : ℝ) < x + 1 at hceil
    linarith
  have hstrict : 4 * (d : ℝ)^2 * L < q := calc
    _ ≤ 4 * (2 * x)^2 * L := by gcongr
    _ = 16 * (48504000000 : ℝ)^2 * (s : ℝ)^2 * L^3 := by dsimp [x]; ring
    _ < q := h
  have hdCap : DG285.strictCap q d := by
    apply (DG29.cap_iff hq).mpr
    change (d : ℝ) < 1 / 2 * Real.sqrt (q / L)
    rw [show (1 / 2 : ℝ) * Real.sqrt (q / L) = Real.sqrt (q / L) / 2 by ring,
      lt_div_iff (by norm_num : (0 : ℝ) < 2), Real.lt_sqrt (by positivity), lt_div_iff hLpos]
    convert hstrict using 1
    ring
  have hmax := DG285.Plane.maximal hq
  have hsmall := DG285.Plane.small hq hmax.1
  have hj : x ≤ (DG285.Plane.johnson q : ℝ) :=
    (Nat.le_ceil x).trans (by exact_mod_cast hmax.2 d hdCap)
  have hjSq : DG285.Plane.johnson q ^ 2 ≤ q := by omega
  have hjSqrt : (DG285.Plane.johnson q : ℝ) ≤ Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast hjSq
  refine ⟨le_min hj (hj.trans hjSqrt), ?_⟩
  have hjLeSq := Nat.le_self_pow (by decide : 2 ≠ 0) (DG285.Plane.johnson q)
  omega

#print axioms johnson_ceil

end Andreev.Routing
