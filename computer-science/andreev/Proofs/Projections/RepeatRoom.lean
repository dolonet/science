import ModularNode

namespace Andreev.Modular

private theorem repeat_exp {x : ℝ} (hx : 1 ≤ x) {t : ℕ} (ht : 10 * x ≤ (t : ℝ)) :
    4 * Real.exp x ≤ (2 : ℝ)^t := by
  have hlog := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at hlog
  have hlog₂ : (1 / 2 : ℝ) ≤ Real.log 2 := by norm_num at hlog ⊢; linarith
  have hlog₄ := Real.log_le_sub_one_of_pos (show 0 < (4 : ℝ) by norm_num)
  have htlog := mul_le_mul_of_nonneg_left hlog₂ (Nat.cast_nonneg t : 0 ≤ (t : ℝ))
  have h : Real.log 4 + x ≤ (t : ℝ) * Real.log 2 := by linarith
  calc
    4 * Real.exp x = Real.exp (Real.log 4 + x) := by
      rw [Real.exp_add, Real.exp_log (by norm_num : 0 < (4 : ℝ))]
    _ ≤ Real.exp ((t : ℝ) * Real.log 2) := Real.exp_le_exp.mpr h
    _ = (2 : ℝ)^t := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num : 0 < (2 : ℝ))]

private theorem repeat_size (p d t : ℕ) (hp : p ≤ t) (ht : 1000000000000000000 ≤ t) :
    let m := 16*((factor p t)^d + 1)^2
    48504000000 * (32*(2*m+1)^2) ≤ t^(8*d+1) := by
  intro m
  have ht₁ : 1 ≤ t := (by decide : 1 ≤ 1000000000000000000).trans ht
  have hf : factor p t ≤ t^2 := by
    unfold factor
    rw [pow_two]
    exact Nat.mul_le_mul_left _ ((Nat.sub_le _ _).trans hp)
  have hd : (factor p t)^d ≤ t^(2*d) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left hf d
  have hd₁ : 1 ≤ t^(2*d) := one_le_pow_of_one_le ht₁ _
  have hm : m ≤ 64 * t^(4*d) := by
    have h : (factor p t)^d + 1 ≤ 2 * t^(2*d) := by omega
    calc
      m ≤ 16 * (2 * t^(2*d))^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2)
      _ = 64 * t^(4*d) := by
        rw [mul_pow, ← pow_mul, show 2*d*2 = 4*d by omega]
        ring
  have hm₁ : 1 ≤ t^(4*d) := one_le_pow_of_one_le ht₁ _
  have h : 2*m+1 ≤ 129 * t^(4*d) := by omega
  calc
    48504000000 * (32*(2*m+1)^2) ≤ 48504000000 * (32*(129*t^(4*d))^2) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h 2))
    _ = (48504000000 * 32 * 129^2) * t^(8*d) := by
      rw [mul_pow, ← pow_mul, show 4*d*2 = 8*d by omega]
      ring
    _ ≤ t^(8*d+1) := by
      rw [pow_succ t (8*d), mul_comm (t^(8*d)) t]
      exact Nat.mul_le_mul_right _ ((by decide : 48504000000 * 32 * 129^2 ≤
        1000000000000000000).trans ht)

theorem repeat_room (p d : ℕ) {r : ℝ} (hr : 0 < r) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ q : ℕ, N ≤ q →
      ∃ t : ℕ, 0 < t ∧ 4 * Real.exp ((q : ℝ)^η) ≤ (2 : ℝ)^t ∧
        ∃ m : ℕ, 16*((factor p t)^d + 1)^2 ≤ m+1 ∧
          48504000000 * ((32*(2*m+1)^2 : ℕ) : ℝ) ≤ (q : ℝ)^r := by
  let η : ℝ := r / (100 * ((d : ℝ) + 1))
  have hη : 0 < η := div_pos hr (by positivity)
  let A : ℝ := max (p : ℝ) 1000000000000000000
  have hA : 0 ≤ A := (Nat.cast_nonneg p).trans (le_max_left _ _)
  refine ⟨η, hη, ⌈A ^ η⁻¹⌉₊, ?_⟩
  intro q hq
  have hq₀ : 0 ≤ (q : ℝ) := Nat.cast_nonneg q
  let x := (q : ℝ)^η
  have hAx : A ≤ x := by
    have h := Real.rpow_le_rpow (Real.rpow_nonneg hA _) ((Nat.le_ceil _).trans
      (Nat.cast_le.mpr hq)) hη.le
    rw [← Real.rpow_mul hA, inv_mul_cancel hη.ne', Real.rpow_one] at h
    exact h
  have hx : (12 : ℝ) ≤ x :=
    (by norm_num : (12 : ℝ) ≤ 1000000000000000000).trans ((le_max_right _ _).trans hAx)
  let t := ⌈10*x⌉₊
  have ht : 10*x ≤ (t : ℝ) := Nat.le_ceil _
  have hxt : x ≤ (t : ℝ) := by linarith
  have ht₂ : (t : ℝ) ≤ x^2 := by
    have h := Nat.ceil_lt_add_one (show 0 ≤ 10*x by linarith)
    change (t : ℝ) < 10*x+1 at h
    have hmul := mul_nonneg (show 0 ≤ x - 12 by linarith) (show 0 ≤ x by linarith)
    nlinarith
  have hp : p ≤ t := Nat.cast_le.mp ((le_max_left _ _).trans (hAx.trans hxt))
  have ht₀ : 1000000000000000000 ≤ t := Nat.cast_le.mp (by
    exact (le_max_right (p : ℝ) (1000000000000000000 : ℝ)).trans (hAx.trans hxt))
  let m := 16*((factor p t)^d + 1)^2
  refine ⟨t, (by omega), repeat_exp (by linarith) ht, m, Nat.le_succ _, ?_⟩
  have hsize := repeat_size p d t hp ht₀
  change 48504000000 * (32*(2*m+1)^2) ≤ t^(8*d+1) at hsize
  calc
    48504000000 * ((32*(2*m+1)^2 : ℕ) : ℝ) ≤ (t : ℝ)^(8*d+1) := by
      exact_mod_cast hsize
    _ ≤ (x^2)^(8*d+1) := pow_le_pow_left (Nat.cast_nonneg t) ht₂ _
    _ = x^(2*(8*d+1)) := (pow_mul _ _ _).symm
    _ = (q : ℝ)^(η * ((2*(8*d+1) : ℕ) : ℝ)) := by
      rw [Real.rpow_mul hq₀, Real.rpow_natCast]
    _ ≤ (q : ℝ)^r := by
      have hq₁ : 1 ≤ (q : ℝ) := by
        by_contra! h
        have h' := Real.rpow_le_rpow hq₀ h.le hη.le
        rw [Real.one_rpow] at h'
        change x ≤ 1 at h'
        linarith
      refine Real.rpow_le_rpow_of_exponent_le hq₁ ?_
      dsimp [η]
      have hden : 0 < 100 * ((d : ℝ) + 1) := by positivity
      rw [div_mul_eq_mul_div, div_le_iff hden]
      push_cast
      have hd : 0 ≤ (d : ℝ) := Nat.cast_nonneg d
      have hdr := mul_nonneg hd hr.le
      nlinarith

#print axioms Andreev.Modular.repeat_room

end Andreev.Modular
