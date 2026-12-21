import OrderDensity
import CubeGap

namespace Andreev.Cuts

open Andreev.Bit

theorem cube_power (q : ℕ → ℕ) : PowerGap q cubeCap (1/3) := by
  intro ε hε
  refine ⟨max 8 ⌈(2 : ℝ)^ε⁻¹⌉₊, ?_⟩
  intro i hi
  rw [max_le_iff] at hi
  have hbase : 1 ≤ (q i : ℝ) := by exact_mod_cast (show 1 ≤ q i by omega)
  constructor
  · exact (Real.rpow_le_rpow_of_exponent_le hbase (sub_le_self _ hε.le)).trans
      (cube_gap (q i) hi.1)
  · have htwo : 2 ≤ (q i : ℝ)^ε :=
      (Real.rpow_inv_le_iff_of_pos (by norm_num) (by positivity) hε).mp
        (Nat.ceil_le.mp hi.2)
    let y := (q i : ℝ)^(1/3 : ℝ)
    have hy : 1 ≤ y := Real.one_le_rpow hbase (by norm_num)
    have hyq : y ≤ (q i : ℝ) := by
      simpa only [Real.rpow_one] using
        (Real.rpow_le_rpow_of_exponent_le hbase (by norm_num : (1/3 : ℝ) ≤ 1))
    have hcap : (cubeCap (q i) : ℝ) = (q i : ℝ) - ⌈y⌉₊ :=
      Nat.cast_sub (Nat.ceil_le.mpr hyq)
    calc
      min ((cubeCap (q i) : ℝ) + 1) ((q i : ℝ) - cubeCap (q i))
          ≤ (q i : ℝ) - cubeCap (q i) := min_le_right _ _
      _ = (⌈y⌉₊ : ℝ) := by rw [hcap, sub_sub_cancel]
      _ ≤ y * (q i : ℝ)^ε := by
        linarith [Nat.ceil_lt_add_one ((zero_le_one' ℝ).trans hy),
          mul_le_mul_of_nonneg_left htwo ((zero_le_one' ℝ).trans hy)]
      _ = (q i : ℝ)^(1/3 + ε) := (Real.rpow_add (by positivity) _ _).symm

#print axioms Andreev.Cuts.cube_power

end Andreev.Cuts
