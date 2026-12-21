import DegreeWindow
import RealWindow

namespace Andreev.Cuts

open Andreev.Network

/-- Degree windows with real lower thresholds. -/
def RealWindows (q k : ℕ → ℕ) : Prop :=
  ∃ A θ : ℝ, 1 < A ∧ 0 < θ ∧ θ < 1 ∧ ∃ N : ℝ, ∀ t : ℝ, N ≤ t →
    ∃ j : ℕ, t ≤ (q j : ℝ) ∧ (q j : ℝ) ≤ t^A ∧
      (q j : ℝ)^θ ≤ min ((k (q j) : ℝ)+1) ((q j : ℝ)-k (q j))

/-- Taking the ceiling of a real threshold costs at most one in the exponent. -/
theorem real_thresholds (q k : ℕ → ℕ) : RealWindows q k ↔ DegreeWindow q k := by
  constructor
  · rintro ⟨A, θ, a, pos, small, T, window⟩
    exact real_window a pos small T window
  · rintro ⟨A, θ, a, pos, small, N, window⟩
    refine ⟨A + 1, θ, by linarith, pos, small, max (N : ℝ) (max 2 ((2 : ℝ)^A)),
      fun t ht => ?_⟩
    obtain ⟨hN, ht⟩ := max_le_iff.mp ht
    obtain ⟨hTwo, hPower⟩ := max_le_iff.mp ht
    have nonneg : 0 ≤ t := by linarith
    have leCeil : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
    have ceilBound : (⌈t⌉₊ : ℝ) ≤ 2 * t := by
      have := Nat.ceil_lt_add_one nonneg
      linarith
    obtain ⟨j, low, high, gap⟩ := window ⌈t⌉₊ (by exact_mod_cast hN.trans leCeil)
    refine ⟨j, leCeil.trans (by exact_mod_cast low), ?_, gap⟩
    calc
      (q j : ℝ) ≤ (⌈t⌉₊ : ℝ)^A := high
      _ ≤ (2 * t)^A := Real.rpow_le_rpow (Nat.cast_nonneg _) ceilBound (by linarith)
      _ = (2 : ℝ)^A * t^A := Real.mul_rpow (by norm_num) nonneg
      _ ≤ t * t^A := mul_le_mul_of_nonneg_right hPower (Real.rpow_nonneg nonneg _)
      _ = t^(A + 1) := by rw [Real.rpow_add (by linarith : 0 < t), Real.rpow_one, mul_comm]

#print axioms Andreev.Cuts.real_thresholds

end Andreev.Cuts
