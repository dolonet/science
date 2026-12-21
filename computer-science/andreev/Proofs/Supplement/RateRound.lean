import FieldSelection
import LogMargin

namespace Andreev.Bit

noncomputable def rateThreshold (τ A : ℝ) (s : ℕ) : ℝ :=
  A * (((s : ℝ) + 2) * (Real.logb 2 ((s : ℝ) + 2)) ^ 2) ^ (1 / τ)

private theorem eventually_le_shift_rpow {r c : ℝ} (hr : 0 < r) (hc : 0 ≤ c) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s → c ≤ ((s : ℝ) + 2) ^ r := by
  obtain ⟨N, hN⟩ := exists_nat_ge (c ^ r⁻¹)
  refine ⟨N, fun s hs => ?_⟩
  have hs' : (N : ℝ) ≤ s := by exact_mod_cast hs
  rw [← Real.rpow_inv_rpow hc hr.ne']
  exact Real.rpow_le_rpow (Real.rpow_nonneg hc _) (by linarith) hr.le

private theorem rateThreshold_bounds {τ A δ C M : ℝ} (hτ : 0 < τ) (hA : 0 < A)
    (hδ : 0 < δ) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      M ≤ rateThreshold τ A s ∧ C * rateThreshold τ A s ≤ ((s : ℝ) + 2) ^ (1 / τ + δ) := by
  have hα : 0 < 1 / τ := one_div_pos.mpr hτ
  obtain ⟨N₁, hN₁⟩ := eventually_le_shift_rpow hα (div_nonneg hM hA.le)
  obtain ⟨N₂, hN₂⟩ :=
    eventually_le_shift_rpow (show 0 < δ / 2 by positivity) (mul_nonneg hC hA.le)
  obtain ⟨N₃, hN₃⟩ :=
    Andreev.Network.log_margin (show 0 < τ * δ / 6 by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun s hs => ?_⟩
  have hs₁ := (le_max_left N₁ (max N₂ N₃)).trans hs
  have hs₂ := (le_max_left N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hs)
  have hs₃ := (le_max_right N₂ N₃).trans ((le_max_right N₁ (max N₂ N₃)).trans hs)
  let x : ℝ := (s : ℝ) + 2
  have hx₂ : 2 ≤ x := le_add_of_nonneg_left (Nat.cast_nonneg s)
  have hx : 0 < x := by linarith
  have hlog : 1 ≤ Real.logb 2 x := by
    rw [← Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) hx₂
  have hlog_lower : 1 ≤ (Real.logb 2 x) ^ 2 := by nlinarith
  have hlog_upper : (Real.logb 2 x)^2 ≤ x ^ (τ * (δ / 2)) := by
    have hm := hN₃ (s + 2) (hs₃.trans (Nat.le_add_right s 2))
    rw [Nat.cast_add, Nat.cast_ofNat, show 3 * (τ * δ / 6) = τ * (δ / 2) by ring] at hm
    change 2 * (Real.logb 2 x)^2 ≤ x ^ (τ * (δ / 2)) at hm
    nlinarith [sq_nonneg (Real.logb 2 x)]
  change M ≤ A * (x * (Real.logb 2 x)^2) ^ (1 / τ) ∧
    C * (A * (x * (Real.logb 2 x)^2) ^ (1 / τ)) ≤ x ^ (1 / τ + δ)
  rw [Real.mul_rpow hx.le (sq_nonneg _)]
  constructor
  · have hfactor : 1 ≤ ((Real.logb 2 x)^2) ^ (1 / τ) := by
      simpa only [Real.one_rpow] using Real.rpow_le_rpow zero_le_one hlog_lower hα.le
    have hbase : M ≤ A * x ^ (1 / τ) := by
      rw [mul_comm]
      exact (div_le_iff hA).mp (hN₁ s hs₁)
    rw [← mul_assoc]
    exact hbase.trans (le_mul_of_one_le_right (by positivity) hfactor)
  · have hfactor : ((Real.logb 2 x)^2) ^ (1 / τ) ≤ x ^ (δ / 2) := by
      calc
        _ ≤ (x ^ (τ * (δ / 2))) ^ (1 / τ) :=
          Real.rpow_le_rpow (sq_nonneg _) hlog_upper hα.le
        _ = _ := by
          rw [← Real.rpow_mul hx.le]
          congr 1
          field_simp [hτ.ne']; ring
    calc
      _ = (C * A) * (x ^ (1 / τ) * ((Real.logb 2 x)^2) ^ (1 / τ)) := by ring
      _ ≤ x ^ (δ / 2) * (x ^ (1 / τ) * x ^ (δ / 2)) :=
        mul_le_mul (hN₂ s hs₂) (mul_le_mul_of_nonneg_left hfactor (by positivity))
          (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hx, ← Real.rpow_add hx]
        congr 1
        ring

/-- Round a real threshold up to a prime and to a positive power of a fixed prime. -/
theorem round_prime_and_power {p B : ℕ} (hp : p.Prime) {X : ℝ}
    (hX : (max 2 B : ℕ) ≤ X) :
    (∃ q : ℕ, q.Prime ∧ B < q ∧ X ≤ q ∧ (q : ℝ) ≤ (p : ℝ) * X) ∧
    (∃ d : ℕ, 0 < d ∧ B < p ^ d ∧ X ≤ ((p ^ d : ℕ) : ℝ) ∧
      ((p ^ d : ℕ) : ℝ) ≤ (p : ℝ) * X) := by
  haveI : Fact p.Prime := ⟨hp⟩
  let a := ⌊X⌋₊
  have ha := Nat.le_floor hX
  have ha₂ : 2 ≤ a := (le_max_left 2 B).trans ha
  have haB : B ≤ a := (le_max_right 2 B).trans ha
  have hX₀ : 0 ≤ X := (Nat.cast_nonneg _).trans hX
  have haX : (a : ℝ) ≤ X := Nat.floor_le hX₀
  have hround {q : ℕ} (hlo : a < q) (hhi : q ≤ p * a) :
      B < q ∧ X ≤ q ∧ (q : ℝ) ≤ (p : ℝ) * X := by
    refine ⟨haB.trans_lt hlo, ((Nat.floor_lt hX₀).mp hlo).le, ?_⟩
    exact (by exact_mod_cast hhi : (q : ℝ) ≤ (p : ℝ) * (a : ℝ)).trans
      (mul_le_mul_of_nonneg_left haX (Nat.cast_nonneg _))
  obtain ⟨hprime, hlo, hhi⟩ := primeAbove_bounds ha₂
  obtain ⟨hpowlo, hpowhi, _⟩ := powerAbove_bounds p ha₂
  refine ⟨⟨(primeAbove a).q, hprime, hround hlo (hhi.trans ?_)⟩, ?_⟩
  · exact Nat.mul_le_mul_right a hp.two_le
  · refine ⟨(powerAbove p a ha₂).d, ?_, ?_⟩
    · exact (powerAbove p a ha₂).positive
    · exact hround hpowlo hpowhi

/-- At every sufficiently large size, both kinds of field order meet the rate bound. -/
theorem rateThreshold_round {τ A δ : ℝ} (hτ : 0 < τ) (hA : 0 < A)
    {p : ℕ} (hp : p.Prime) (B : ℕ) (hδ : 0 < δ) :
    ∃ N : ℕ, ∀ s : ℕ, N ≤ s →
      let X := rateThreshold τ A s
      let U := ((s : ℝ) + 2) ^ (1 / τ + δ)
      (∃ q : ℕ, q.Prime ∧ B < q ∧ X ≤ q ∧ (q : ℝ) ≤ (p : ℝ) * X ∧ (q : ℝ) ≤ U) ∧
      (∃ d : ℕ, 0 < d ∧ B < p ^ d ∧ X ≤ ((p ^ d : ℕ) : ℝ) ∧
        ((p ^ d : ℕ) : ℝ) ≤ (p : ℝ) * X ∧ ((p ^ d : ℕ) : ℝ) ≤ U) := by
  obtain ⟨N, hN⟩ := rateThreshold_bounds hτ hA hδ
    (Nat.cast_nonneg p) (Nat.cast_nonneg (max 2 B))
  refine ⟨N, fun s hs => ?_⟩
  obtain ⟨hlower, hupper⟩ := hN s hs
  obtain ⟨⟨q, hq, hqB, hqX, hqP⟩, ⟨d, hd, hdB, hdX, hdP⟩⟩ :=
    round_prime_and_power hp hlower
  exact ⟨⟨q, hq, hqB, hqX, hqP, hqP.trans hupper⟩,
    ⟨d, hd, hdB, hdX, hdP, hdP.trans hupper⟩⟩

end Andreev.Bit

#print axioms Andreev.Bit.round_prime_and_power
#print axioms Andreev.Bit.rateThreshold_round
