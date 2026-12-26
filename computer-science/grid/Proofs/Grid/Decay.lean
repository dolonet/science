import Grid.Asymptotic
/-! An explicit estimate for the exponential errors in the cube. -/
namespace Grid.Cube
open Finset Estimates

theorem poly_decay (t : ℕ) :
    (t:ℚ)*(3/4:ℚ)^t ≤ 64*(6/7:ℚ)^t := by
  let z : ℚ := 7/8
  have hp : 0 < z := by norm_num [z]
  have hs := single_le_sum (s:=range (t+1)) (f:=fun i : ℕ => ((i:ℚ)+1)*z^i)
    (fun i _ => by positivity) (show t ∈ range (t+1) by simp)
  have h := hs.trans (triangular_le hp.le (by norm_num [z]) _)
  have hz : (1:ℚ)/(1-z)^2 = 64 := by norm_num [z]
  rw [hz] at h
  dsimp only at h
  rw [show (3:ℚ)/4 = z*(6/7) by norm_num [z],mul_pow,← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  linarith only [h,pow_nonneg hp.le t]

theorem width_le (d : ℕ) : d+1 ≤ 2^d := by
  induction d with
  | zero => simp
  | succ k h => rw [pow_succ]; omega

theorem cube_error {f : ℕ → ℚ} {q : ℚ}
    (h : ∀ d : ℕ, |f d - q| ≤ 20 * (2^d:ℕ) * (3/4:ℚ)^(2^d)) : Converges f q := by
  refine geometric_limit_full (by norm_num : (0:ℚ) < 20*64)
    (by norm_num : (0:ℚ) ≤ 6/7) (by norm_num) (n₀:=0) ?_
  intro d _
  refine (h d).trans ?_
  rw [mul_assoc,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((poly_decay _).trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num)
      (Nat.le_of_succ_le (width_le d))) (by norm_num))) (by norm_num)

theorem scale (t : ℕ) :
    mu t = rho (2*t) * (3/4:ℚ)^t := by
  rw [mu,rho,pow_mul,← mul_pow]
  norm_num [beta]

theorem decay (t : ℕ) : mu (2*t) ≤ mu t :=
  pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

end Grid.Cube
