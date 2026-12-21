import CostJohnson
import ScopedVNP

namespace Andreev.Cost

open DG285.Plane DG29.NW Andreev.VNP

private theorem johnson_lt_root {q : ℕ} (hq : 2 ≤ q) :
    (johnson q : ℝ) < Real.sqrt (q : ℝ) := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hbase : (1 : ℝ) < 2 := by norm_num
  have hlog : 1 ≤ Real.logb 2 q := by
    rw [← Real.logb_self_eq_one hbase]
    exact Real.logb_le_logb_of_le hbase (by norm_num) hq'
  have hcap := (johnson_test hq).mp (le_refl (johnson q))
  apply Real.lt_sqrt_of_sq_lt
  nlinarith [mul_nonneg (sq_nonneg (johnson q : ℝ)) (sub_nonneg.mpr hlog)]

private theorem ceil_root_lt {q : ℕ} (hq : 3 ≤ q) : ⌈Real.sqrt (q : ℝ)⌉₊ < q := by
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hroot : Real.sqrt (q : ℝ) ≤ q - 1 := by
    apply (Real.sqrt_le_left (by linarith : 0 ≤ (q : ℝ) - 1)).mpr
    nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) q)]
  have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (q : ℝ))
  exact_mod_cast (show (↑⌈Real.sqrt (q : ℝ)⌉₊ : ℝ) < q by linarith)

theorem ceil_root_window {q : ℕ} (hq : 16 ≤ q) :
    johnson q ≤ ⌈Real.sqrt (q : ℝ)⌉₊ ∧ ⌈Real.sqrt (q : ℝ)⌉₊ ≤ q / 3 := by
  constructor
  · have h := (johnson_lt_root (by omega : 2 ≤ q)).le.trans (Nat.le_ceil _)
    exact_mod_cast h
  · apply (Nat.le_div_iff_mul_le (by decide : 0 < 3)).mpr
    have hq' : (16 : ℝ) ≤ q := by exact_mod_cast hq
    have hroot : Real.sqrt (q : ℝ) ≤ q / 4 := by
      apply (Real.sqrt_le_left (by linarith : 0 ≤ (q : ℝ) / 4)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hq') (Nat.cast_nonneg (α := ℝ) q)]
    have hceil := Nat.ceil_lt_add_one (Real.sqrt_nonneg (q : ℝ))
    exact_mod_cast (show (↑⌈Real.sqrt (q : ℝ)⌉₊ : ℝ) * 3 ≤ q by linarith)

theorem johnson_rate_eventually_lt (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ q : ℕ, N ≤ q → (((johnson q : ℝ) + 1) / q) < ε := by
  refine ⟨max 2 (⌈(2 / ε)^2⌉₊ + 1), fun q hq => ?_⟩
  have htwo : 2 ≤ q := (le_max_left _ _).trans hq
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast htwo
  have hcut : (⌈(2 / ε)^2⌉₊ : ℕ) < q := by
    have := (le_max_right 2 (⌈(2 / ε)^2⌉₊ + 1)).trans hq
    omega
  have hcut' : (↑⌈(2 / ε)^2⌉₊ : ℝ) < q := by exact_mod_cast hcut
  have hsq := (Nat.le_ceil ((2 / ε)^2)).trans_lt hcut'
  have hroot : 2 / ε < Real.sqrt (q : ℝ) := Real.lt_sqrt_of_sq_lt hsq
  have hlarge := (div_lt_iff hε).mp hroot
  have hone : 1 ≤ Real.sqrt (q : ℝ) := Real.one_le_sqrt.mpr (by linarith)
  have hmul : 2 * Real.sqrt (q : ℝ) < ε * q := by
    calc
      _ < (Real.sqrt (q : ℝ) * ε) * Real.sqrt (q : ℝ) :=
        mul_lt_mul_of_pos_right hlarge (by linarith)
      _ = ε * (Real.sqrt (q : ℝ))^2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  apply (div_lt_iff (by linarith : 0 < (q : ℝ))).mpr
  linarith [johnson_lt_root htwo]

theorem prime_ceil_root (R : Type) [Field R] :
    Complete (PrimeNW R (fun q => ⌈Real.sqrt (q : ℝ)⌉₊)) := by
  refine prime_scoped R _ (fun j => ?_) (B := 16) (fun _ => ceil_root_window)
  apply ceil_root_lt
  change 3 ≤ Nat.nth Nat.Prime (j + 1)
  have h : Nat.nth Nat.Prime 0 < Nat.nth Nat.Prime (j + 1) :=
    Nat.nth_strictMono Nat.infinite_setOf_prime (show 0 < j + 1 by omega)
  rw [Nat.zeroth_prime_eq_two] at h
  omega

theorem power_ceil_root (p : ℕ) [Fact p.Prime] (R : Type) [Field R] :
    Complete (ExtNW p R (fun q => ⌈Real.sqrt (q : ℝ)⌉₊)) := by
  refine power_scoped p R _ (fun j => ?_) (B := 16) (fun _ => ceil_root_window)
  apply ceil_root_lt
  exact (by omega : 3 ≤ j + 3).trans (power_bound p j).1

#print axioms Andreev.Cost.ceil_root_window
#print axioms Andreev.Cost.johnson_rate_eventually_lt
#print axioms Andreev.Cost.prime_ceil_root
#print axioms Andreev.Cost.power_ceil_root

end Andreev.Cost
