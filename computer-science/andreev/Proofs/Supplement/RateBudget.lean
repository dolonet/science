import RateOrder
import HighTheorem

namespace Andreev.Bit

open Andreev.Network

theorem rate_budget {C s q k : ℕ} (hc : 0 < C)
    (test : RateCheck 194016000000 (C*(s+2)) q k) :
    k < q ∧ (C:ℝ) * (((s:ℝ)+2) * Real.logb 2 ((s:ℝ)+2)) * Real.logb 2 q ≤
      highMargin q k := by
  let d := rateNeed 194016000000 (C*(s+2)) q
  obtain ⟨hq,hk,le,h2⟩ := test
  have large : s+2 ≤ d := by
    refine le_trans (Nat.le_mul_of_pos_left _ hc) ?_
    exact le_trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 194016000000))
      (Nat.le_mul_of_pos_right _ (by positivity))
  have small : (s:ℝ)+2 ≤ (q:ℝ) := by exact_mod_cast large.trans (hk.trans le)
  have hq0 : 0 < (q:ℝ) := by exact_mod_cast (show 0 < q by omega)
  have log : Real.logb 2 q ≤ (Nat.log 2 q + 1 : ℕ) := by
    apply (Real.logb_le_iff_le_rpow (by norm_num) hq0).2
    rw [Real.rpow_natCast]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) q).le
  have hp : 0 ≤ Real.logb 2 ((s:ℝ)+2) :=
    Real.logb_nonneg (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) s])
  have mono := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by positivity) small
  have budget :
      (C:ℝ) * (((s:ℝ)+2) * Real.logb 2 ((s:ℝ)+2)) * Real.logb 2 q ≤ d := by
    change _ ≤ (rateNeed 194016000000 (C*(s+2)) q : ℝ)
    simp only [rateNeed,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
    rw [← mul_assoc, mul_assoc ((C:ℝ) * ((s:ℝ)+2)), pow_two]
    have lr : Real.logb 2 q ≤ (Nat.log 2 q : ℝ) + 1 := by exact_mod_cast log
    exact mul_le_mul (le_mul_of_one_le_left (by positivity) (by norm_num))
      (mul_le_mul (mono.trans lr) lr (hp.trans mono) (by positivity))
      (mul_nonneg hp (hp.trans mono)) (by positivity)
  have sq : ((d:ℝ) * Real.sqrt q)^2 ≤ ((q:ℝ)-k)^2 := by
    rw [mul_pow,Real.sq_sqrt hq0.le,← Nat.cast_sub le]
    exact_mod_cast h2
  have bound : (d:ℝ) * Real.sqrt q ≤ (q:ℝ)-k := by
    have := sq_le_sq.mp sq
    rwa [abs_of_nonneg (by positivity),abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))] at this
  have ds : 0 < d := by omega
  have sr := Real.sqrt_pos.2 hq0
  have gap := lt_of_lt_of_le (mul_pos (by exact_mod_cast ds : 0 < (d:ℝ)) sr) bound
  exact ⟨by exact_mod_cast sub_pos.mp gap,le_min (budget.trans (by exact_mod_cast hk))
    (budget.trans ((le_div_iff sr).2 bound))⟩

#print axioms rate_budget

end Andreev.Bit
