import VerifierRoom

namespace Andreev.Cuts

theorem dense_choice {q : ℕ → ℕ} {C : ℕ}
    (dense : ∀ t : ℕ, 3 ≤ t → ∃ i, t ≤ q i ∧ q i ≤ C * t)
    {β γ : ℝ} (pos : 0 < β) (gap : 1 / β < γ) (M : ℕ) :
    ∃ S : ℕ, ∀ s : ℕ, S ≤ s → ∃ i, M ≤ q i ∧
      (s : ℝ) ≤ (q i : ℝ)^β ∧ (q i : ℝ) ≤ (s : ℝ)^γ := by
  let a := 1 / β
  let K := max M 3
  have ha : 0 < a := one_div_pos.mpr pos
  have hd : 0 < γ - a := sub_pos.mpr gap
  have power_threshold {d A : ℝ} (hd : 0 < d) (hA : 0 ≤ A) :
      ∃ N : ℕ, ∀ s : ℕ, N ≤ s → A ≤ (s : ℝ)^d := by
    refine ⟨⌈A ^ d⁻¹⌉₊, fun s hs => ?_⟩
    have hs' : A ^ d⁻¹ ≤ (s : ℝ) := (Nat.ceil_le.mp hs)
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hA _) hs' hd.le
    rwa [← Real.rpow_mul hA, inv_mul_cancel hd.ne', Real.rpow_one] at h
  obtain ⟨N, hN⟩ := power_threshold ha (show 0 ≤ (K : ℝ) by positivity)
  obtain ⟨L, hL⟩ := power_threshold hd (show 0 ≤ 2 * (C : ℝ) by positivity)
  refine ⟨max 1 (max N L), fun s hs => ?_⟩
  have hspos : 0 < (s : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one ((le_max_left 1 _).trans hs))
  have hNL : max N L ≤ s := (le_max_right 1 _).trans hs
  let x := (s : ℝ)^a
  let t := ⌈x⌉₊
  have hKx : (K : ℝ) ≤ x := hN s ((le_max_left N L).trans hNL)
  have hxt : x ≤ (t : ℝ) := Nat.le_ceil x
  have hKt : K ≤ t := by exact_mod_cast hKx.trans hxt
  obtain ⟨i, hti, hi⟩ := dense t ((le_max_right M 3).trans hKt)
  refine ⟨i, (le_max_left M 3).trans (hKt.trans hti), ?_, ?_⟩
  · have hxβ : x ^ β = (s : ℝ) := by
      have hab : a * β = 1 := by
        rw [show a = β⁻¹ from one_div β, inv_mul_cancel pos.ne']
      rw [← Real.rpow_mul hspos.le, hab, Real.rpow_one]
    rw [← hxβ]
    exact Real.rpow_le_rpow (Real.rpow_nonneg hspos.le _) (hxt.trans (by exact_mod_cast hti))
      pos.le
  · have hx : 0 ≤ x := Real.rpow_nonneg hspos.le _
    have h1x : 1 ≤ x := by
      have h1K : 1 ≤ K := (by decide : 1 ≤ 3).trans (le_max_right M 3)
      exact (by exact_mod_cast h1K : (1 : ℝ) ≤ K).trans hKx
    have ht : (t : ℝ) ≤ 2 * x := (Nat.ceil_lt_add_one hx).le.trans (by linarith)
    have hgap := hL s ((le_max_right N L).trans hNL)
    calc
      (q i : ℝ) ≤ (C : ℝ) * (t : ℝ) := by exact_mod_cast hi
      _ ≤ (2 * (C : ℝ)) * x := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using
          mul_le_mul_of_nonneg_left ht (show 0 ≤ (C : ℝ) by positivity)
      _ ≤ (s : ℝ)^(γ - a) * x := mul_le_mul_of_nonneg_right hgap hx
      _ = (s : ℝ)^γ := by
        rw [← Real.rpow_add hspos, sub_add_cancel]

end Andreev.Cuts

#print axioms Andreev.Cuts.dense_choice
