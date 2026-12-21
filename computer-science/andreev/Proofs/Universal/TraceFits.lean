import TraceReal
import TraceSource

namespace Andreev.Bit

open DG285.Membership.FieldInput

/-- The order bounds stored in a trace input follow from the numerical
hypotheses of either sufficient condition. -/
theorem trace_input_limits {s k q C : ℕ} (hs : 2 ≤ s) (hC : 0 < C)
    (gap : (C : ℝ) * s ≤ (q : ℝ) - k) :
    s ≤ q ∧ k < q := by
  have room : C*s+k ≤ q := by exact_mod_cast (le_sub_iff_add_le.mp gap)
  have size := Nat.le_mul_of_pos_left s hC
  omega

theorem separate_limits {s k q m : ℕ} (hq : q = 4^m)
    (wide : ((2 : ℝ)^40) * s ≤ min (k : ℝ) (Real.sqrt q))
    (gap : ((2 : ℝ)^40) * s ≤ (q : ℝ) - k) :
    2^40 * s ≤ 2^m ∧ 2^40 * s ≤ k ∧ 2^40 * s ≤ q-k := by
  have root : Real.sqrt (q : ℝ) = (2 : ℝ) ^ m := by
    rw [hq, Nat.cast_pow, show ((4 : ℕ) : ℝ) = (2 : ℝ)^2 by norm_num,
      ← pow_mul, Nat.mul_comm 2 m, pow_mul, Real.sqrt_sq (by positivity)]
  rw [root, le_min_iff] at wide
  have high : 2^40*s+k ≤ q := by exact_mod_cast le_sub_iff_add_le.mp gap
  exact ⟨by exact_mod_cast wide.2, by exact_mod_cast wide.1, Nat.le_sub_of_add_le high⟩

theorem trace_input_gap {s k q C : ℕ} (hs : 2 ≤ s)
    (gap : (C : ℝ) * s * Real.logb 2 s ≤ (q : ℝ) - k) :
    (C : ℝ) * s ≤ (q : ℝ) - k := by
  have h : (1:ℝ) ≤ Real.logb 2 s := by
    rw [← Real.logb_self_eq_one (by norm_num : (1:ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hs)
  exact (le_mul_of_one_le_right (by positivity) h).trans gap

#print axioms trace_input_limits
#print axioms separate_limits
#print axioms trace_input_gap

end Andreev.Bit
