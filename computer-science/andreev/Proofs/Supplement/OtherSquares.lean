import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Andreev.Lines

/-- The grid bounds imply the degree-two matrix bounds. -/
theorem other_square_grid {s P r k : ℕ} (hs : 2 ≤ s) (hr : 2 ≤ r)
    (hP : 8 * (s - 1) < P) (hk : P * (s - 1) ≤ k)
    (hg : 2 * s * P - s ^ 2 + 1 ≤ P ^ (2 * r) - k) :
    2 * s ^ 2 ≤ P ^ r ∧ 2 * s ^ 2 ≤ k + 1 ∧
      2 * s ^ 2 + 1 ≤ P ^ (2 * r) - k := by
  have hfour : 4 * s ≤ P := by omega
  have htwo : 2 * s ≤ P := by omega
  have hpower : P ^ 2 ≤ P ^ r := Nat.pow_le_pow_right (by omega) hr
  have hsize := Nat.mul_le_mul htwo htwo
  have hcap : 2 * s ^ 2 ≤ k := by
    have hpred : s ≤ 2 * (s - 1) := by omega
    calc
      2 * s ^ 2 = 2 * s * s := by ring
      _ ≤ 2 * s * (2 * (s - 1)) := Nat.mul_le_mul_left _ hpred
      _ = 4 * s * (s - 1) := by ring
      _ ≤ P * (s - 1) := Nat.mul_le_mul_right _ hfour
      _ ≤ k := hk
  have hrows : 3 * s ^ 2 ≤ 2 * s * P := by
    have h := Nat.mul_le_mul_left (2 * s) htwo
    nlinarith only [h, Nat.zero_le (s ^ 2)]
  exact ⟨le_trans (by nlinarith only [hsize, Nat.zero_le (s ^ 2)]) hpower,
    by omega, by omega⟩

/-- The large-base bounds imply the degree-two matrix bounds. -/
theorem other_square_large {s P r k : ℕ} (hs : 2 ≤ s) (hr : 3 ≤ r)
    (hP : 3 * (s + 1) ^ 2 ≤ P) (hk : 2 * s ^ 2 + 2 * s - 2 ≤ k)
    (hg : 3 * s ^ 2 + 3 * s - 2 ≤ P ^ (2 * r) - k) :
    2 * s ^ 2 ≤ P ^ r ∧ 2 * s ^ 2 ≤ k + 1 ∧
      2 * s ^ 2 + 1 ≤ P ^ (2 * r) - k := by
  have hsize : 2 * s ^ 2 ≤ P := by
    nlinarith only [hP, Nat.zero_le s, Nat.zero_le (s ^ 2)]
  have hpos : 0 < P := by
    nlinarith only [hP, Nat.zero_le s, Nat.zero_le (s ^ 2)]
  have hpower : P ≤ P ^ r := by
    simpa only [pow_one] using Nat.pow_le_pow_right hpos (by omega : 1 ≤ r)
  have hrows : 2 * s ^ 2 + 1 ≤ 3 * s ^ 2 + 3 * s - 2 := by omega
  exact ⟨hsize.trans hpower, by omega, hrows.trans hg⟩

end Andreev.Lines

#print axioms Andreev.Lines.other_square_grid
#print axioms Andreev.Lines.other_square_large
