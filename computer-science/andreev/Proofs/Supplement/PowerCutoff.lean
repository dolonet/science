import FieldSelection
import FixedFactor
import PointExponent

namespace Andreev.Bit

/-- At fixed characteristic, the two strict size thresholds give the exact
budget required by the characteristic-dependent construction. -/
theorem power_cutoff (p : ℕ) [hp : Fact p.Prime] {θ : ℝ} (pos : 0 < θ)
    {d : ℕ} (size : (4 : ℝ) ≤ d * θ) (k : ℕ → ℕ) :
    ∃ B : ℕ, p ≤ B ∧ ∀ s h : ℕ, let q := p ^ h
      B < q → (s + 2) ^ d < q →
      (q : ℝ) ^ θ ≤ min ((k q : ℝ) + 1) ((q : ℝ) - k q) →
      2 ≤ h ∧ (48504000000 : ℝ) * ((s : ℝ) + 2) * Real.logb 2 q ≤
        fixedMargin p h (k q) := by
  have two := hp.out.two_le
  by_cases upper : θ ≤ 1
  · let β := θ / 4
    let γ := min θ (1 / 2)
    have hβ : 0 < β := by dsimp [β]; positivity
    have gap : β < γ := lt_min (by dsimp [β]; linarith) (by dsimp [β]; linarith)
    obtain ⟨N, point⟩ := Andreev.Cuts.point_exponent hβ gap (min_le_right _ _)
      (show 0 < (p : ℝ) * 48504000000 by positivity)
    refine ⟨max p N, le_max_left _ _, ?_⟩
    intro s h q large growth window
    have hpq : p < q := lt_of_le_of_lt (le_max_left _ _) large
    have hh : 2 ≤ h := by
      by_contra! hsmall
      have small : q ≤ p ^ 1 := Nat.pow_le_pow_right hp.out.pos (by omega)
      rw [pow_one] at small
      exact (not_le_of_gt hpq) small
    have hq : 1 ≤ (q : ℝ) := by exact_mod_cast (show 1 ≤ q by omega)
    have growthReal : ((s : ℝ) + 2) ^ d ≤ (q : ℝ) := by exact_mod_cast growth.le
    have powered := Real.rpow_le_rpow (by positivity) growthReal hβ.le
    rw [← Real.rpow_natCast_mul (by positivity : 0 ≤ (s : ℝ) + 2)] at powered
    have budget : (s : ℝ) + 2 ≤ (q : ℝ) ^ β := by
      have exp : 1 ≤ (d : ℝ) * β := by dsimp [β]; linarith
      calc
        (s : ℝ) + 2 = ((s : ℝ) + 2) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ ((s : ℝ) + 2) ^ ((d : ℝ) * β) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith [Nat.cast_nonneg (α := ℝ) s]) exp
        _ ≤ _ := powered
    refine ⟨hh, point_to_fixed two hh (by positivity) ?_⟩
    calc
      (p : ℝ) * (48504000000 * ((s : ℝ) + 2)) ≤
          ((p : ℝ) * 48504000000) * (q : ℝ) ^ β := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_left budget (by positivity)
      _ ≤ _ := point q (k q) (le_of_lt (lt_of_le_of_lt (le_max_right _ _) large))
        ((Real.rpow_le_rpow_of_exponent_le hq (min_le_left _ _)).trans window)
  · refine ⟨p, le_rfl, ?_⟩
    intro s h q large _ window
    have hq : 1 < (q : ℝ) := by exact_mod_cast (show 1 < q by omega)
    have window_le : (q : ℝ) ^ θ ≤ (q : ℝ) ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      exact window.trans ((min_le_right _ _).trans (sub_le_self _ (by positivity)))
    exact (upper ((Real.rpow_le_rpow_left_iff hq).mp window_le)).elim

/-- The selected field has least exponent above the cutoff and the size power,
and its order is at most the larger threshold multiplied by the fixed prime. -/
theorem powerAbove_cutoff (p : ℕ) [hp : Fact p.Prime] {θ : ℝ} (pos : 0 < θ)
    {d : ℕ} (size : (4 : ℝ) ≤ d * θ) {k : ℕ → ℕ} (N : ℕ)
    (window : ∀ h : ℕ, let q := p ^ h
      N < q → (q : ℝ) ^ θ ≤ min ((k q : ℝ) + 1) ((q : ℝ) - k q)) :
    ∃ (B : ℕ) (two : 2 ≤ B), ∀ s : ℕ, let a := max B ((s + 2) ^ d)
      let pick := powerAbove p a (two.trans (le_max_left _ _))
      a < pick.q ∧ pick.q ≤ p * a ∧ (∀ j, a < p ^ j → pick.d ≤ j) ∧
      2 ≤ pick.d ∧
      (48504000000 : ℝ) * ((s : ℝ) + 2) * Real.logb 2 pick.q ≤
        fixedMargin p pick.d (k pick.q) := by
  obtain ⟨B, hpB, enough⟩ := power_cutoff p pos size k
  refine ⟨max B N, (hp.out.two_le.trans hpB).trans (le_max_left _ _), ?_⟩
  intro s a pick
  obtain ⟨above, bound, least⟩ := powerAbove_bounds p
    (show 2 ≤ a from ((hp.out.two_le.trans hpB).trans (le_max_left B N)).trans
      (le_max_left _ _))
  have hB : B < pick.q := ((le_max_left B N).trans (le_max_left _ _)).trans_lt above
  have hN : N < pick.q := ((le_max_right B N).trans (le_max_left _ _)).trans_lt above
  have hd : (s + 2) ^ d < pick.q := (le_max_right _ _).trans_lt above
  exact ⟨above, bound, least, enough s pick.d hB hd (window pick.d hN)⟩

end Andreev.Bit

#print axioms Andreev.Bit.power_cutoff
#print axioms Andreev.Bit.powerAbove_cutoff
