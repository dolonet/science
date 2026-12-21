import CostJohnson

open Filter

namespace Andreev.Cost

theorem log_upper_eventually (δ : ℝ) (hd : 0 < δ) :
    ∃ N : ℕ, ∀ {s q : ℕ}, N ≤ s → 1 ≤ q →
      (q : ℝ) ≤ 18 * (s : ℝ)^2 * Real.logb 2 s →
      Real.logb 2 q ≤ (2 + δ) * Real.logb 2 s := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hbase := Real.log_pos hb
  have htend : Tendsto (fun s : ℕ => 18 * Real.logb 2 s) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) ((Real.tendsto_logb_atTop hb).comp
      (tendsto_natCast_atTop_atTop : Tendsto (fun s : ℕ => (s : ℝ)) atTop atTop))
  have hsmall := htend.eventually
    (Real.isLittleO_log_id_atTop.def (div_pos (mul_pos hd hbase) (by norm_num : (0 : ℝ) < 18)))
  obtain ⟨N, hN⟩ := eventually_atTop.mp hsmall
  refine ⟨max N 2, ?_⟩
  intro s q hs hq hbound
  have hs' : (1 : ℝ) < s := by
    exact_mod_cast (show 1 < s from lt_of_lt_of_le (by decide : 1 < 2) ((le_max_right N 2).trans hs))
  have hspos : (0 : ℝ) < s := zero_lt_one.trans hs'
  have hy : 0 < 18 * Real.logb 2 s := mul_pos (by norm_num) (Real.logb_pos hb hs')
  have hqpos : (0 : ℝ) < q := by exact_mod_cast (Nat.succ_le_iff.mp hq)
  have hlog : Real.logb 2 (18 * Real.logb 2 s) ≤ δ * Real.logb 2 s := by
    rw [Real.logb, div_le_iff hbase]
    calc
      Real.log (18 * Real.logb 2 s) ≤ |Real.log (18 * Real.logb 2 s)| := le_abs_self _
      _ ≤ δ * Real.log 2 / 18 * (18 * Real.logb 2 s) := by
        simpa only [Real.norm_eq_abs, id_eq, abs_of_pos hy] using hN s ((le_max_left N 2).trans hs)
      _ = δ * Real.logb 2 s * Real.log 2 := by ring
  calc
    Real.logb 2 q ≤ Real.logb 2 ((s : ℝ)^2 * (18 * Real.logb 2 s)) :=
      (Real.logb_le_logb hb hqpos (mul_pos (pow_pos hspos _) hy)).2 (by
        simpa only [mul_assoc, mul_left_comm, mul_comm] using hbound)
    _ = 2 * Real.logb 2 s + Real.logb 2 (18 * Real.logb 2 s) := by
      rw [Real.logb_mul (pow_pos hspos _).ne' hy.ne', Real.logb_pow hspos]
      norm_num
    _ ≤ (2 + δ) * Real.logb 2 s := by linarith

end Andreev.Cost

#print axioms Andreev.Cost.log_upper_eventually
