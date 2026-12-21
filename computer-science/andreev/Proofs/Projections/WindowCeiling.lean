import WindowRoom
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace Andreev.Network

/-- A real power bound on positive integer bases implies an integer polynomial bound. -/
theorem window_ceiling (A : ℝ) (B d : ℕ) :
    ∃ C e : ℕ, ∀ i j q : ℕ, 1 ≤ B * (i+1)^d → j ≤ q →
      (q : ℝ) ≤ ((B * (i+1)^d : ℕ) : ℝ)^A →
      j ≤ C * (i+1)^e := by
  obtain ⟨D, hD⟩ := exists_nat_ge A
  refine ⟨B^D, d*D, ?_⟩
  intro i j q hbase hj hq
  have hbaseReal : 1 ≤ ((B * (i+1)^d : ℕ) : ℝ) := by exact_mod_cast hbase
  have hp := Real.rpow_le_rpow_of_exponent_le hbaseReal hD
  rw [Real.rpow_natCast] at hp
  have hbound : q ≤ (B * (i+1)^d)^D := by exact_mod_cast hq.trans hp
  simpa only [mul_pow, pow_mul] using hj.trans hbound

#print axioms Andreev.Network.window_ceiling

end Andreev.Network
