import Grid.OverlapSum

/-! A uniform constant for the refined error estimate. -/
namespace Grid.OverlapBound

theorem small_loss (b : ℕ) (hb : 0 < b) (hs : b < 12) :
    1 ≤ 9 * (b:ℚ) * (2/3:ℚ)^b := by
  have h : b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 ∨ b = 8 ∨ b = 9 ∨ b = 10 ∨ b = 11 := by omega
  rcases h with (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> norm_num

theorem nine {b n r : ℕ} (hb : 0 < b) (hr : 0 < r) (hn : b+r = n)
    (q : ℚ) (hq : q ≤ 1) (hu : q ≤ (n:ℚ)/r*(20*b/3+24)*(2/3:ℚ)^b + 4*(2/3:ℚ)^b) :
    q ≤ 9 * (b:ℚ)*n/r * (2/3:ℚ)^b := by
  have hr' : (0:ℚ) < r := by exact_mod_cast hr
  have hc : 1 ≤ (n:ℚ)/r := by rw [one_le_div hr']; exact_mod_cast (show r ≤ n by omega)
  rw [mul_div_assoc]
  by_cases hs : b < 12
  · refine (hq.trans (small_loss b hb hs)).trans ?_
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by positivity) hc) (by positivity)
  have he : (20:ℚ)*b/3+28 ≤ 9*b := by linarith [(show (12:ℚ) ≤ b by exact_mod_cast (not_lt.mp hs))]
  apply hu.trans
  rw [← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ (n:ℚ)/r),hc]

end Grid.OverlapBound
