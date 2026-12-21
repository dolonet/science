import SignSize

namespace Andreev.Signs

theorem sign_margin {q m k : ℕ} (hq : 2 ≤ q) (hm : 0 < m)
    (root : 3000 * (m : ℝ) ≤ Real.sqrt q)
    (room : 1000 * (m : ℝ) * Real.sqrt q + k ≤ q) :
    let d := 2 * (6 * m)
    let M := ⌈16 * (d : ℝ) * Real.sqrt q⌉₊
    100 * ((2 * d : ℕ) : ℝ) ≤ Real.sqrt q ∧
      d < M ∧ 3 * (6 * m) ≤ q ∧ 3 * M + m + k ≤ q := by
  intro d M
  have hd : 0 < d := by
    dsimp [d]
    positivity
  have hd_cast : (d : ℝ) = 12 * (m : ℝ) := by
    dsimp [d]
    push_cast
    ring
  have small : 100 * ((2 * d : ℕ) : ℝ) ≤ Real.sqrt q := by
    push_cast
    rw [hd_cast]
    linarith
  have hm_real : (1 : ℝ) ≤ m := by exact_mod_cast (Nat.succ_le_of_lt hm)
  have hsqrt : 1 ≤ Real.sqrt q := by linarith
  have d_scale : (d : ℝ) ≤ (d : ℝ) * Real.sqrt q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg d)
  have m_scale : (m : ℝ) ≤ (m : ℝ) * Real.sqrt q := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hsqrt (Nat.cast_nonneg m)
  have d_lt : d < M := by
    have hceil : 16 * (d : ℝ) * Real.sqrt q ≤ (M : ℝ) := Nat.le_ceil _
    have hlt : (d : ℝ) < M := by linarith
    exact_mod_cast hlt
  have m_room : (3 : ℝ) * (6 * (m : ℝ)) ≤ q := by
    linarith
  have hM : (M : ℝ) ≤ 17 * d * Real.sqrt q := (sign_size hq hd small).2.2
  rw [hd_cast] at hM
  have M_room : (3 : ℝ) * (M : ℝ) + m + k ≤ q := by linarith
  exact ⟨small, d_lt, by exact_mod_cast m_room, by exact_mod_cast M_room⟩

end Andreev.Signs

#print axioms Andreev.Signs.sign_margin
