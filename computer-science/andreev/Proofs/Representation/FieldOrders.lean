import AllFields
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Nat.Log
import Mathlib.NumberTheory.Bertrand

namespace Andreev.Network

def target (B s : ℕ) := (B + 2 ^ 128) * s ^ 2 * (Nat.log 2 s + 1) ^ 3

theorem target_bounds (B : ℕ) {s : ℕ} (hs : 2 ≤ s) :
    B ≤ target B s ∧ 2 ≤ target B s ∧
      (2 : ℝ) ^ 128 * (s : ℝ) ^ 2 * (Real.logb 2 s) ^ 3 ≤ (target B s : ℝ) ∧
      target B s ≤ (B + 2 ^ 128) * s ^ 5 := by
  have hs_pos : 0 < s := by omega
  have hscale : B + 2 ^ 128 ≤ target B s := by
    unfold target
    exact (Nat.le_mul_of_pos_right _ (pow_pos hs_pos _)).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (Nat.succ_pos _) _))
  have htwo : 2 ≤ B + 2 ^ 128 := by
    calc
      2 ≤ 2 ^ (128 : ℕ) := by norm_num
      _ ≤ B + 2 ^ 128 := Nat.le_add_left _ _
  refine ⟨(Nat.le_add_right _ _).trans hscale, htwo.trans hscale, ?_, ?_⟩
  · have hb : (1 : ℝ) < 2 := by norm_num
    have hs_real : (0 : ℝ) < s := by exact_mod_cast hs_pos
    have hlog : Real.logb 2 s ≤ ((Nat.log 2 s + 1 : ℕ) : ℝ) := by
      apply (Real.logb_le_iff_le_rpow hb hs_real).2
      rw [Real.rpow_natCast]
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s).le
    have hs_one : (1 : ℝ) ≤ s := by
      exact_mod_cast (show 1 ≤ s by omega)
    simp only [target, Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
    have hbase : (2 : ℝ) ^ 128 ≤ (B : ℝ) + 2 ^ 128 := le_add_of_nonneg_left (Nat.cast_nonneg B)
    have hcubic : (Real.logb 2 s) ^ 3 ≤ ((Nat.log 2 s : ℝ) + 1) ^ 3 :=
      pow_le_pow_left (Real.logb_nonneg hb hs_one) (by exact_mod_cast hlog) _
    exact mul_le_mul (mul_le_mul_of_nonneg_right hbase (by positivity)) hcubic
      (pow_nonneg (Real.logb_nonneg hb hs_one) _) (by positivity)
  · have hlog : Nat.log 2 s + 1 ≤ s := by
      exact Nat.succ_le_of_lt (Nat.log_lt_of_lt_pow hs_pos.ne' (Nat.lt_two_pow s))
    unfold target
    rw [show (5 : ℕ) = 2 + 3 by decide, pow_add, ← mul_assoc]
    exact Nat.mul_le_mul_left _ (pow_le_pow_left' hlog 3)

theorem prime_order {a : ℕ} (ha : 2 ≤ a) : ∃ q, Nat.Prime q ∧ a ≤ q ∧ q ≤ 2 * a := by
  obtain ⟨q, hq, hlower, hupper⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  exact ⟨q, hq, hlower.le, hupper⟩

theorem power_order {a p : ℕ} (ha : 2 ≤ a) (hp : Nat.Prime p) :
    ∃ h : ℕ, 0 < h ∧ a ≤ p ^ h ∧ p ^ h ≤ p * a := by
  have hb : 1 < p := hp.one_lt
  have hpos : 0 < Nat.clog p a := Nat.clog_pos hb ha
  refine ⟨Nat.clog p a, hpos, Nat.le_pow_clog hb a, ?_⟩
  calc
    p ^ Nat.clog p a = p * p ^ (Nat.clog p a).pred := by
      rw [← pow_succ', show (Nat.clog p a).pred + 1 = Nat.clog p a from
        Nat.succ_pred_eq_of_pos hpos]
    _ ≤ p * a := Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self hb ha).le

#print axioms target
#print axioms target_bounds
#print axioms prime_order
#print axioms power_order

end Andreev.Network
