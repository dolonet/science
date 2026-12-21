import FreshOrbit
import Mathlib.Logic.Equiv.Fin

namespace Andreev.Subfield

open Function
open scoped BigOperators

/-- Shifting a finite sum by one preserves it when its endpoints agree. -/
theorem rotate_sum {r : ℕ} {K : Type} [AddCommMonoid K]
    (z : ℕ → K) (h : z r = z 0) :
    (∑ i : Fin r, z (i.val + 1)) = ∑ i : Fin r, z i.val := by
  cases r with
  | zero => simp
  | succ n =>
    rw [Fin.sum_univ_eq_sum_range (fun j => z (j + 1)), Fin.sum_univ_eq_sum_range z,
      Finset.sum_range_succ (fun j => z (j + 1)), Finset.sum_range_succ' z, h]

/-- The successor permutation of the indices of an orbit. -/
def orbitNext {r : ℕ} (_hr : 2 ≤ r) : Fin r ≃ Fin r := finRotate r

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

/-- Moving to the successor index applies Frobenius, including at the wraparound. -/
theorem Extension.orbit_next (z : K) (i : Fin r) :
    q.σ^[(orbitNext q.length i).val] z = q.σ (q.σ^[i.val] z) := by
  cases r with
  | zero => exact Fin.elim0 i
  | succ n =>
    rw [orbitNext, coe_finRotate]
    split
    · rename_i hi
      rw [hi, Fin.val_last, ← iterate_succ_apply' (q.σ : K → K) n z, q.cycle]
      rfl
    · exact iterate_succ_apply' _ _ _

#print axioms Andreev.Subfield.rotate_sum
#print axioms Andreev.Subfield.Extension.orbit_next

end Andreev.Subfield
