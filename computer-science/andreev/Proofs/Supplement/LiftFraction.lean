import LiftRoots

namespace Andreev.Nonprime

theorem fractions {q : ℕ} (hq : 1 ≤ q) :
    root 9 q ≤ (q : ℝ) ^ (2/15 : ℝ) ∧
    (q : ℝ) ^ (2/15 : ℝ) ≤ root 6 q ∧
    (q : ℝ) ^ (2/15 : ℝ) * root 5 q = root 3 q := by
  have hqReal : (1 : ℝ) ≤ q := by exact_mod_cast hq
  unfold root
  refine ⟨Real.rpow_le_rpow_of_exponent_le hqReal ?_,
    Real.rpow_le_rpow_of_exponent_le hqReal ?_, ?_⟩
  · norm_num
  · norm_num
  · rw [← Real.rpow_add (by positivity : 0 < (q : ℝ))]
    norm_num

end Andreev.Nonprime

#print axioms Andreev.Nonprime.fractions
