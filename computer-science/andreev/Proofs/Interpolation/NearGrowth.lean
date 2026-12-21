import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Andreev.Bit

theorem near_growth {r : ℝ} (pos : 0 < r) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ x q : ℕ, 2 ≤ x → x ^ d ≤ q → (x : ℝ) ≤ (q : ℝ) ^ r := by
  obtain ⟨d, hd⟩ := exists_nat_ge (max 1 (1 / r))
  have hd1 : (1 : ℝ) ≤ d := (le_max_left _ _).trans hd
  have hdr : (1 : ℝ) ≤ (d : ℝ) * r :=
    (div_le_iff pos).mp ((le_max_right _ _).trans hd)
  refine ⟨d, by exact_mod_cast hd1, ?_⟩
  intro x q hx hq
  have hx1 : (1 : ℝ) ≤ x := by exact_mod_cast (Nat.le_of_succ_le hx)
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hq' : (x : ℝ) ^ d ≤ (q : ℝ) := by exact_mod_cast hq
  calc
    (x : ℝ) = (x : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
    _ ≤ (x : ℝ) ^ ((d : ℝ) * r) := Real.rpow_le_rpow_of_exponent_le hx1 hdr
    _ = ((x : ℝ) ^ d) ^ r := Real.rpow_natCast_mul hx0 d r
    _ ≤ (q : ℝ) ^ r := Real.rpow_le_rpow (pow_nonneg hx0 _) hq' pos.le

end Andreev.Bit

#print axioms Andreev.Bit.near_growth
