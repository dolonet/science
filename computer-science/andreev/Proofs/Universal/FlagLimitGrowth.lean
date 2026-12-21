import CostLoss

namespace Andreev.Cost

open Filter

/-- Any fixed power of the logarithmic row budget is eventually below the
circuit size. The row count also eventually exceeds every fixed bound. -/
theorem flag_log_growth (u a : ℕ) :
    ∃ N : ℕ, 2 ≤ N ∧ ∀ s : ℕ, N ≤ s →
      let t := ⌈Real.logb 2 (s : ℝ)⌉₊
      a ≤ t ∧ (2 * ((t + 4) * t)) ^ u ≤ s := by
  let A := (24 / (Real.log 2)^2)^u
  have hb : (1 : ℝ) < 2 := by norm_num
  have hA : 0 < A := by dsimp [A]; positivity
  have small := (Real.isLittleO_pow_log_id_atTop (n := 2*u)).def (one_div_pos.mpr hA)
  obtain ⟨M, hM⟩ := eventually_atTop.mp small
  refine ⟨max 2 (max ⌈M⌉₊ (2^a)), le_max_left _ _, ?_⟩
  intro s hs
  obtain ⟨hs2, hs'⟩ := max_le_iff.mp hs
  obtain ⟨hsM, hsA⟩ := max_le_iff.mp hs'
  have hs2R : (2 : ℝ) ≤ s := by exact_mod_cast hs2
  have hspos : (0 : ℝ) < s := by linarith only [hs2R]
  let x := Real.logb 2 (s : ℝ)
  let t := ⌈x⌉₊
  change a ≤ t ∧ (2 * ((t + 4) * t)) ^ u ≤ s
  have hx : 1 ≤ x := by
    simpa only [Real.logb_self_eq_one hb] using
      Real.logb_le_logb_of_le hb (by norm_num : (0 : ℝ) < 2) hs2R
  have hat : (a : ℝ) ≤ (t : ℝ) := by
    have hpow : (2 : ℝ)^a ≤ s := by exact_mod_cast hsA
    have hlog := Real.logb_le_logb_of_le hb (pow_pos (by norm_num : (0 : ℝ) < 2) a) hpow
    rw [Real.logb_pow (by norm_num : (0 : ℝ) < 2), Real.logb_self_eq_one hb, mul_one] at hlog
    exact hlog.trans (Nat.le_ceil x)
  refine ⟨by exact_mod_cast hat, ?_⟩
  have ht := Nat.ceil_lt_add_one ((zero_le_one' ℝ).trans hx)
  have hD : 2 * (((t : ℝ) + 4) * t) ≤ 24 * x^2 := by
    calc
      2 * (((t : ℝ) + 4) * t) ≤ 2 * ((6*x) * (2*x)) := by gcongr <;> linarith
      _ = 24 * x^2 := by ring
  have hlogs : 0 ≤ Real.log (s : ℝ) := Real.log_nonneg (by linarith only [hs2R])
  have hdom : Real.log (s : ℝ) ^ (2*u) ≤ 1 / A * (s : ℝ) := by
    simpa only [Real.norm_eq_abs, id_eq, abs_of_nonneg (pow_nonneg hlogs _),
      abs_of_pos hspos] using hM _ ((Nat.ceil_le).mp hsM)
  have hfactor : (24 * x^2)^u = A * Real.log (s : ℝ) ^ (2*u) := by
    have hterm : 24 * x^2 = (24 / (Real.log 2)^2) * Real.log (s : ℝ)^2 := by
      dsimp [x, Real.logb]
      ring
    rw [hterm, mul_pow, pow_mul]
  have hresult : (2 * (((t : ℝ) + 4) * t)) ^ u ≤ (s : ℝ) := by
    calc
      (2 * (((t : ℝ) + 4) * t)) ^ u ≤ (24*x^2)^u :=
        pow_le_pow_left (by positivity) hD u
      _ = A * Real.log (s : ℝ) ^ (2*u) := hfactor
      _ ≤ A * (1 / A * (s : ℝ)) := mul_le_mul_of_nonneg_left hdom hA.le
      _ = (s : ℝ) := by field_simp [hA.ne']
  exact_mod_cast hresult

end Andreev.Cost

#print axioms Andreev.Cost.flag_log_growth
