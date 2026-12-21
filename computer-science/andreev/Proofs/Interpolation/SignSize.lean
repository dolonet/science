import PointBound

namespace Andreev.Signs

theorem sign_size {q d : ℕ} (hq : 2 ≤ q) (hd : 0 < d)
    (small : 100 * ((2 * d : ℕ) : ℝ) ≤ Real.sqrt q) :
    let M := ⌈16 * (d : ℝ) * Real.sqrt q⌉₊
    0 < M ∧ M < q ∧ (M : ℝ) ≤ 17 * d * Real.sqrt q := by
  dsimp only
  have hqReal : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hdReal : (1 : ℝ) ≤ d := by exact_mod_cast (Nat.succ_le_of_lt hd)
  have hsqrt : 1 ≤ Real.sqrt q := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by linarith)
  have hproduct : 1 ≤ (d : ℝ) * Real.sqrt q := by
    calc
      1 ≤ (d : ℝ) := hdReal
      _ = (d : ℝ) * 1 := (mul_one _).symm
      _ ≤ (d : ℝ) * Real.sqrt q := mul_le_mul_of_nonneg_left hsqrt (by positivity)
  have hbudget : 200 * (d : ℝ) * Real.sqrt q ≤ q := by
    push_cast at small
    calc
      200 * (d : ℝ) * Real.sqrt q ≤ Real.sqrt q * Real.sqrt q :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
      _ = q := Real.mul_self_sqrt (by positivity)
  have hceil := Nat.ceil_lt_add_one
    (show 0 ≤ 16 * (d : ℝ) * Real.sqrt q by positivity)
  have hbound : (⌈16 * (d : ℝ) * Real.sqrt q⌉₊ : ℝ) ≤ 17 * d * Real.sqrt q := by
    linarith
  refine ⟨Nat.ceil_pos.mpr (by linarith), ?_, hbound⟩
  have hlt : (⌈16 * (d : ℝ) * Real.sqrt q⌉₊ : ℝ) < q := by linarith
  exact_mod_cast hlt

end Andreev.Signs

#print axioms Andreev.Signs.sign_size
