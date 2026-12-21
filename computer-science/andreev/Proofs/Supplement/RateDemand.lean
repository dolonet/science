import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Positivity

namespace Andreev.Bit

theorem exists_rate_demand_bound (τ : ℝ) (hτ : 0 < τ) (C : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ s q : ℕ, 2 ≤ s → 2 ≤ q →
      A * (((s : ℝ) + 2) * (Real.logb 2 ((s : ℝ) + 2)) ^ 2) ^ (1 / τ) ≤ (q : ℝ) →
      (q : ℝ) ≤ ((s : ℝ) + 2) ^ (1 / τ + 1) →
      (↑(C * s * (Nat.log 2 q + 1) ^ 2 : ℕ) : ℝ) ≤ (q : ℝ) ^ τ := by
  let k : ℝ := 1 / τ + 2
  let M : ℝ := max 1 ((C : ℝ) * k ^ 2)
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hMk : (C : ℝ) * k ^ 2 ≤ M := le_max_right _ _
  refine ⟨M ^ (1 / τ), Real.rpow_pos_of_pos hM _, ?_⟩
  intro s q hs hq hlower hupper
  let x : ℝ := (s : ℝ) + 2
  let L : ℝ := Real.logb 2 x
  have hs2 : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hx2 : 2 ≤ x := by dsimp [x]; linarith
  have hx : 0 < x := lt_of_lt_of_le (by norm_num) hx2
  have hqnat : 0 < q := lt_of_lt_of_le (by decide) hq
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hqnat
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hL : 1 ≤ L := by
    calc
      1 = Real.logb 2 2 := (Real.logb_self_eq_one hbase).symm
      _ ≤ L := Real.logb_le_logb_of_le hbase (by norm_num) hx2
  change M ^ (1 / τ) * (x * L ^ 2) ^ (1 / τ) ≤ (q : ℝ) at hlower
  change (q : ℝ) ≤ x ^ (1 / τ + 1) at hupper
  have hlogq : (Nat.log 2 q : ℝ) ≤ Real.logb 2 (q : ℝ) := by
    apply (Real.le_logb_iff_rpow_le hbase hqpos).2
    rw [Real.rpow_natCast]
    exact_mod_cast Nat.pow_log_le_self 2 (ne_of_gt hqnat)
  have hlogupper : Real.logb 2 (q : ℝ) ≤ (1 / τ + 1) * L := by
    simpa only [Real.logb_rpow_eq_mul_logb_of_pos hx] using
      Real.logb_le_logb_of_le hbase hqpos hupper
  have hlog : (Nat.log 2 q : ℝ) + 1 ≤ k * L := by
    calc
      (Nat.log 2 q : ℝ) + 1 ≤ (1 / τ + 1) * L + L :=
        add_le_add (hlogq.trans hlogupper) hL
      _ = k * L := by dsimp [k]; ring
  have hsle : (s : ℝ) ≤ x := by dsimp [x]; linarith
  have hX : 0 ≤ x * L ^ 2 := mul_nonneg hx.le (sq_nonneg L)
  have hexp : (1 / τ) * τ = 1 := by field_simp [hτ.ne']
  have hpow : M * (x * L ^ 2) ≤ (q : ℝ) ^ τ := by
    have h := Real.rpow_le_rpow
      (mul_nonneg (Real.rpow_nonneg hM.le _) (Real.rpow_nonneg hX _)) hlower hτ.le
    rwa [← Real.mul_rpow hM.le hX, ← Real.rpow_mul (mul_nonneg hM.le hX),
      hexp, Real.rpow_one] at h
  push_cast
  calc
    (C : ℝ) * (s : ℝ) * ((Nat.log 2 q : ℝ) + 1) ^ 2
        ≤ (C : ℝ) * x * (k * L) ^ 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left hsle (Nat.cast_nonneg _))
        (pow_le_pow_left (by positivity) hlog 2) (sq_nonneg _)
        (mul_nonneg (Nat.cast_nonneg _) hx.le)
    _ = ((C : ℝ) * k ^ 2) * (x * L ^ 2) := by ring
    _ ≤ M * (x * L ^ 2) := mul_le_mul_of_nonneg_right hMk hX
    _ ≤ (q : ℝ) ^ τ := hpow

#print axioms Andreev.Bit.exists_rate_demand_bound

end Andreev.Bit
