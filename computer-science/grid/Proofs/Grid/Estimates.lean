import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Algebra.Order.Archimedean
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Appendix C.1. Exact sums and uniform majorants

All finite probabilities are rational. The index of a shift set is its
diameter, one less than the interval length used in the paper.
-/

namespace Grid.Estimates
open Finset
def beta : ℚ := 2/3

theorem betaPos : 0 < beta := by norm_num [beta]
theorem betaLt : beta < 1 := by norm_num [beta]

/-- Geometric series before division, including the case x = 1. -/
theorem geometric (x : ℚ) (n : ℕ) :
    (∑ j ∈ range n, x ^ j) * (1-x) = 1-x^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih, pow_succ]
    ring

theorem patches {x : ℚ} (hx : x < 1) (n : ℕ) :
    (∑ j ∈ range n, x ^ j) = (1-x^n)/(1-x) :=
  (eq_div_iff (by linarith : 1-x ≠ 0)).2 (geometric x n)

def endpoints : ℕ → ℚ
  | 0 => 1
  | j+1 => 2^j

theorem endpoints_total (n : ℕ) : (∑ j ∈ range (n+1), endpoints j) = 2^n := by
  induction n with
  | zero => simp [endpoints]
  | succ n ih =>
    rw [sum_range_succ, ih, endpoints, pow_succ]
    ring

theorem endpoints_pgf (x : ℚ) (n : ℕ) :
    (∑ j ∈ range (n+1), endpoints j * x^j)
      = 1 + x * ∑ j ∈ range n, (2*x)^j := by
  rw [sum_range_succ', mul_sum, add_comm]
  simp only [endpoints, pow_zero, mul_one]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [mul_pow, pow_succ]
  ring

/-- All shifts have the same transverse projection. The subtraction of
x ^ (n + 1) excludes the all-free description once for each shift set. -/
theorem longitudinal {x : ℚ} (hx : 2*x < 1) (n : ℕ) :
    (∑ j ∈ range (n+1), endpoints j * (x^j-x^(n+1))) =
      (1-x)*(1-(2*x)^(n+1))/(1-2*x) := by
  simp only [mul_sub, sum_sub_distrib, ← sum_mul]
  rw [endpoints_pgf, endpoints_total, eq_div_iff (by linarith : 1-2*x ≠ 0)]
  have h := geometric (2*x) n
  rw [pow_succ, pow_succ, mul_pow]
  rw [mul_pow] at h
  linear_combination x*h

theorem triangular (x : ℚ) (n : ℕ) :
    (∑ j ∈ range n, ((j:ℚ)+1)*x^j) * (1-x)^2 =
       1-((n:ℚ)+1)*x^n + (n:ℚ)*x^(n+1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_mul, ih]
    push_cast
    rw [pow_succ x (n+1), pow_succ]
    ring

theorem triangular_le {x : ℚ} (h : 0 ≤ x) (hx : x < 1) (n : ℕ) :
    (∑ j ∈ range n, ((j:ℚ)+1)*x^j) ≤ 1/(1-x)^2 := by
  have hp : 0 < 1-x := by linarith
  rw [le_div_iff (pow_pos hp 2), triangular, pow_succ]
  have hw : 0 ≤ (n:ℚ)*x^n*(1-x) := by positivity
  linarith [pow_nonneg h n]

theorem layers_le (n : ℕ) : (∑ j ∈ range n, beta^j) ≤ 3 := by
  rw [patches betaLt, div_le_iff (by norm_num [beta] : 0 < 1-beta)]
  have := pow_nonneg betaPos.le n
  unfold beta at *
  linarith

theorem transverse_sum {N : ℕ} (hN : 2 ≤ N) (t : ℕ) :
    (∑ a ∈ range t, ∑ j ∈ range N, 2*((a:ℚ)+1)*beta^(N*(a+1)+j))
      < 20*beta^N := by
  let x := beta^N
  have xp : 0 < x := pow_pos betaPos _
  have hx : x ≤ 4/9 := by
    have h := pow_le_pow_of_le_one betaPos.le betaLt.le hN
    exact h.trans (by norm_num [beta])
  have hx1 : x < 1 := by linarith
  calc
    _ ≤ ∑ a ∈ range t, 6*x*(((a:ℚ)+1)*x^a) := by
      apply sum_le_sum
      intro a _
      simp_rw [pow_add, ← mul_assoc, ← mul_sum]
      have h := mul_le_mul_of_nonneg_left (layers_le N)
        (show 0 ≤ 2*((a:ℚ)+1)*beta^(N*(a+1)) from
         mul_nonneg (by positivity) (pow_nonneg betaPos.le _))
      rw [pow_mul, pow_succ] at h ⊢
      dsimp [x]
      linarith only [h]
    _ ≤ 6*x * (1/(1-x)^2) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (triangular_le xp.le hx1 _) (by positivity)
    _ < 20*x := by
      rw [← mul_div_assoc, mul_one, div_lt_iff (pow_pos (by linarith : 0 < 1-x) 2)]
      have hs : 6 < 20*(1-x)^2 := by nlinarith [sq_nonneg (x-4/9)]
      nlinarith [mul_lt_mul_of_pos_right hs xp]

theorem twoPow (k : ℕ) : k+1 ≤ 2^k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ]; omega

/-- At most one extra unit of face loss, independent of dimension. Here
k+2 is the number of active axes, and z is the miss probability. -/
theorem face_bound {N : ℕ} (hN : 2 ≤ N) (k : ℕ) {z : ℚ} (hz : 0 ≤ z)
    (hz' : z ≤ beta) :
    ((k:ℚ)+1) * z^(N*2^k) ≤ z^N := by
  have zb : z ≤ 1 := hz'.trans betaLt.le
  have zn : z^N ≤ 1/2 :=
    (pow_le_pow_left hz hz' N).trans
      ((pow_le_pow_of_le_one betaPos.le betaLt.le hN).trans (by norm_num [beta]))
  have h : ((k:ℚ)+1) * (z^N)^k ≤ 1 := by
    have hk : (k:ℚ)+1 ≤ 2^k := by exact_mod_cast twoPow k
    calc
      _ ≤ (2:ℚ)^k * (z^N)^k := mul_le_mul_of_nonneg_right hk (by positivity)
      _ = (2*z^N)^k := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one k (by positivity) (by linarith)
  rw [pow_mul]
  calc
    _ ≤ ((k:ℚ)+1) * (z^N)^(k+1) :=
      mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (pow_nonneg hz _) (pow_le_one N hz zb) (twoPow k))
        (by positivity)
    _ ≤ z^N := by
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_left (pow_nonneg hz N) h

end Grid.Estimates
