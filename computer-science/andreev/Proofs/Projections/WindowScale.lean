import WindowRoom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Andreev.Network

/-- A polynomial threshold absorbs a fixed cubic bound under any positive power. -/
theorem window_scale {r : ℝ} (pos : 0 < r) (N : ℕ) :
    ∃ B d : ℕ, ∀ i : ℕ, N ≤ B * (i+1)^d ∧
      ∀ q : ℕ, B * (i+1)^d ≤ q →
        (48504000000 : ℝ) * (512 * ((i : ℝ)+1)^3) ≤ (q : ℝ)^r := by
  obtain ⟨D, large⟩ := exists_nat_gt (1 / r)
  have exponent : 1 ≤ (D : ℝ) * r := by
    exact ((div_lt_iff pos).mp large).le
  have nonzero : D ≠ 0 := by
    intro h
    norm_num [h] at exponent
  let C := (N + 1) + 48504000000 * 512
  refine ⟨C^D, 3*D, fun i => ?_⟩
  let t := C * (i+1)^3
  have threshold : C^D * (i+1)^(3*D) = t^D := by
    rw [pow_mul, ← mul_pow]
  rw [threshold]
  have sub : C ≤ t := le_mul_of_one_le_right (Nat.zero_le _)
    (one_le_pow_of_one_le (Nat.succ_le_succ (Nat.zero_le i)) 3)
  have one : 1 ≤ t := (show 1 ≤ C by dsimp [C]; omega).trans sub
  have nle : N ≤ C := by dsimp [C]; omega
  refine ⟨nle.trans (sub.trans (le_self_pow one nonzero)), fun q hq => ?_⟩
  have oneReal : 1 ≤ (t : ℝ) := by exact_mod_cast one
  have hqReal : (t : ℝ)^D ≤ (q : ℝ) := by exact_mod_cast hq
  have CReal : (48504000000 : ℝ) * 512 ≤ (C : ℝ) := by
    have hc : 48504000000 * 512 ≤ C := by dsimp [C]; omega
    exact_mod_cast hc
  calc
    _ = ((48504000000 : ℝ) * 512) * ((i : ℝ)+1)^3 := by rw [mul_assoc]
    _ ≤ (C : ℝ) * ((i : ℝ)+1)^3 := mul_le_mul_of_nonneg_right CReal (by positivity)
    _ = (t : ℝ) := by simp [t]
    _ ≤ (t : ℝ)^((D : ℝ) * r) := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le oneReal exponent
    _ = ((t : ℝ)^D)^r := by rw [Real.rpow_mul (by positivity), Real.rpow_natCast]
    _ ≤ (q : ℝ)^r := Real.rpow_le_rpow (by positivity) hqReal pos.le

#print axioms Andreev.Network.window_scale

end Andreev.Network
