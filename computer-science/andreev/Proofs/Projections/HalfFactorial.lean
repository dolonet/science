import TourCard
import VNPIndices

namespace Andreev.Cuts

private theorem factorial_tail (n j : ℕ) (hn : 1 ≤ n) (hj : j ≤ n) :
    2 ^ (j + 1) * (j.factorial * n.factorial) ≤ (n + j + 1).factorial := by
  induction j with
  | zero =>
    simpa [Nat.factorial_succ] using
      Nat.mul_le_mul_right n.factorial (show 2 ≤ n + 1 by omega)
  | succ j ih =>
    have hfactor : 2 * (j + 1) ≤ n + j + 1 + 1 := by omega
    calc
      2 ^ (j + 1 + 1) * ((j + 1).factorial * n.factorial) =
          (2 * (j + 1)) * (2 ^ (j + 1) * (j.factorial * n.factorial)) := by
        rw [pow_succ, Nat.factorial_succ j]
        ac_rfl
      _ ≤ (n + j + 1 + 1) * (n + j + 1).factorial :=
        Nat.mul_le_mul hfactor (ih (by omega))
      _ = (n + (j + 1) + 1).factorial := (Nat.factorial_succ _).symm

theorem half_factorial (m : ℕ) (hm : 3 ≤ m) :
    2 ^ (m / 2) * ((m / 2 - 1).factorial * (m - m / 2 - 1).factorial) ≤
      (m - 1).factorial := by
  have h := factorial_tail (m - m / 2 - 1) (m / 2 - 1) (by omega) (by omega)
  rwa [show m / 2 - 1 + 1 = m / 2 by omega,
    show m - m / 2 - 1 + (m / 2 - 1) + 1 = m - 1 by omega] at h

end Andreev.Cuts

#print axioms Andreev.Cuts.half_factorial
