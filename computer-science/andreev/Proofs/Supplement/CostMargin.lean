import FixedFactor
import PointExponent
import ReciprocalGap

namespace Andreev.Cuts

/-- Above the prescribed field-size threshold, the fixed-characteristic margin
absorbs the circuit budget and the logarithmic factor. -/
theorem cost_margin (p : ℕ) [hp : Fact p.Prime] {k : ℕ → ℕ} {α : ℝ}
    (pos : 0 < α) (half : α ≤ 1 / 2)
    (law : PowerGap (fun i => p ^ Nat.clog p (i + 3)) k α)
    (η : ℝ) (he : 0 < η) :
    ∃ S : ℕ, ∀ s h : ℕ, S ≤ s → ((s : ℝ) + 2) ^ (1 / α + η) ≤ ((p ^ h : ℕ) : ℝ) →
      2 ≤ h ∧ (48504000000 : ℝ) * s * Real.logb 2 ((p ^ h : ℕ) : ℝ) ≤
        Andreev.Bit.fixedMargin p h (k (p ^ h)) := by
  obtain ⟨β, δ, hβ, hδ, hgap, hrecip⟩ := (reciprocal_gap pos he).1
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.out.pos
  obtain ⟨B, bound⟩ := point_exponent hβ hgap
    (show α - δ ≤ 1 / 2 by linarith) (show 0 < (p : ℝ) * 48504000000 by positivity)
  obtain ⟨N, window⟩ := law δ hδ
  refine ⟨max (max B N) (p + 1), fun s h hs large => ?_⟩
  let q := p ^ h
  have two : 2 ≤ p := hp.out.two_le
  have one_lt_exp : 1 ≤ 1 / α + η := by
    have inverse : (2 : ℝ) ≤ 1 / α :=
      (le_div_iff pos).mpr (by linarith)
    linarith
  have base : 1 ≤ (s : ℝ) + 2 := by
    have hs_nonneg : 0 ≤ (s : ℝ) := by positivity
    linarith only [hs_nonneg]
  have s_add_le : s + 2 ≤ q := by
    have real_le : (s : ℝ) + 2 ≤ (q : ℝ) := by
      calc
        (s : ℝ) + 2 = ((s : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := (Real.rpow_le_rpow_of_exponent_le base one_lt_exp).trans large
    exact_mod_cast real_le
  have sp : p + 1 ≤ s := (le_max_right _ _).trans hs
  have hh : 2 ≤ h := by
    by_contra! hsmall
    have small : q ≤ p ^ 1 := Nat.pow_le_pow_right hp.out.pos (by omega)
    rw [pow_one] at small
    omega
  have qi : p ^ Nat.clog p (q - 3 + 3) = q := by
    rw [Nat.sub_add_cancel (by omega : 3 ≤ q)]
    exact congrArg (p ^ ·) (Nat.clog_pow p h hp.out.one_lt)
  have large_q : max B N ≤ q :=
    (le_max_left _ _).trans (hs.trans (le_trans (Nat.le_add_right s 2) s_add_le))
  have hB : B ≤ q := (le_max_left _ _).trans large_q
  have hN : N ≤ q := (le_max_right _ _).trans large_q
  have margin : (q : ℝ) ^ (α - δ) ≤ min ((k q : ℝ) + 1) ((q : ℝ) - k q) := by
    simpa only [qi] using (window (q - 3) (by simpa only [qi] using hN)).1
  have budget : (s : ℝ) ≤ (q : ℝ) ^ β := by
    have hpow : ((s : ℝ) + 2) ^ (1 / β) ≤ (q : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le base hrecip.le).trans large
    have powered := Real.rpow_le_rpow (by positivity) hpow hβ.le
    rw [← Real.rpow_mul (by positivity : 0 ≤ (s : ℝ) + 2),
      one_div_mul_cancel hβ.ne', Real.rpow_one] at powered
    linarith
  refine ⟨hh, Andreev.Bit.point_to_fixed two hh (by positivity) ?_⟩
  calc
    (p : ℝ) * (48504000000 * s) ≤ ((p : ℝ) * 48504000000) * (q : ℝ) ^ β := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_left budget (by positivity)
    _ ≤ _ := bound q (k q) hB margin

end Andreev.Cuts

#print axioms Andreev.Cuts.cost_margin
