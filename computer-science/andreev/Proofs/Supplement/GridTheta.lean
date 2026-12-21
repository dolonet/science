import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.IsPrimePow

namespace Andreev.Lines

/-- The least power strictly above the size threshold, in characteristic `p`. -/
def thetaGridPower (p s : ℕ) : ℕ :=
  p ^ (Nat.log p (8 * (s - 1)) + 1)

theorem thetaGridPower_spec {p s : ℕ} (hp : p.Prime) (hs : 2 ≤ s) :
    let P := thetaGridPower p s
    IsPrimePow P ∧ 8 * (s - 1) < P ∧ P ≤ p * 8 * (s - 1) ∧
      ∀ e : ℕ, 8 * (s - 1) < p ^ e → P ≤ p ^ e := by
  dsimp only [thetaGridPower]
  have threshold : 8 * (s - 1) ≠ 0 := by omega
  refine ⟨(isPrimePow_nat_iff _).mpr ⟨p, _, hp, Nat.succ_pos _, rfl⟩,
    Nat.lt_pow_succ_log_self hp.one_lt _, ?_, ?_⟩
  · rw [pow_succ, mul_comm (p ^ _), mul_assoc]
    exact Nat.mul_le_mul_left p (Nat.pow_log_le_self p threshold)
  · intro e he
    have hexp := (Nat.lt_pow_iff_log_lt hp.one_lt threshold).mp he
    exact Nat.pow_le_pow_right hp.pos hexp

/-- The fixed-fraction degree window implies the numerical bounds for the line grid. -/
theorem grid_theta_bounds {p s k : ℕ} {θ : ℝ} (hp : p.Prime) (hs : 2 ≤ s)
    (hθ : 0 < θ) (hθ₁ : θ < 1) :
    let r := ⌈1 / θ⌉₊
    let P := thetaGridPower p s
    let q := P ^ (2 * r)
    IsPrimePow P ∧ 2 ≤ r ∧ 8 * (s - 1) < P ∧ P ≤ p * 8 * (s - 1) ∧
      (P : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) ^ θ ∧
      max (P * (s - 1)) (2 * s * P) < P ^ 2 ∧
      ((q : ℝ) ^ θ ≤ (min (k + 1) (q - k) : ℕ) →
        P * (s - 1) ≤ k ∧ 2 * s * P - s ^ 2 + 1 ≤ q - k ∧ P ^ 2 ≤ q - k) := by
  intro r P q
  obtain ⟨hP, big, upper, _⟩ := thetaGridPower_spec hp hs
  have hr : 2 ≤ r := by
    change 1 + 1 ≤ ⌈1 / θ⌉₊
    apply Nat.add_one_le_ceil_iff.mpr
    rw [Nat.cast_one, lt_div_iff hθ, one_mul]
    exact hθ₁
  have hθr : 1 ≤ (r : ℝ) * θ := (div_le_iff hθ).mp (Nat.le_ceil (1 / θ))
  have hPn : 1 ≤ P := by omega
  have hPr : 1 ≤ (P : ℝ) := by exact_mod_cast hPn
  have hPq : (P : ℝ) ^ (2 : ℕ) ≤ (q : ℝ) ^ θ := by
    change (P : ℝ) ^ (2 : ℕ) ≤ ((P ^ (2 * r) : ℕ) : ℝ) ^ θ
    rw [Nat.cast_pow, ← Real.rpow_natCast_mul (zero_le_one.trans hPr), ← Real.rpow_two]
    apply Real.rpow_le_rpow_of_exponent_le hPr
    push_cast
    linarith
  have degree : P * (s - 1) < P ^ 2 := by
    rw [pow_two, mul_comm P (s - 1)]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  have lines : 2 * s * P < P ^ 2 := by
    rw [pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  refine ⟨hP, hr, big, upper, hPq, max_lt_iff.mpr ⟨degree, lines⟩, ?_⟩
  intro hwin
  have square : P ^ 2 ≤ min (k + 1) (q - k) := by
    exact_mod_cast hPq.trans hwin
  have hk := square.trans (min_le_left (k + 1) (q - k))
  have hgap := square.trans (min_le_right (k + 1) (q - k))
  refine ⟨by omega, ?_, hgap⟩
  calc
    2 * s * P - s ^ 2 + 1 ≤ 2 * s * P + 1 :=
      Nat.add_le_add_right (Nat.sub_le _ _) 1
    _ ≤ q - k := (Nat.succ_le_of_lt lines).trans hgap

end Andreev.Lines

#print axioms Andreev.Lines.thetaGridPower_spec
#print axioms Andreev.Lines.grid_theta_bounds
