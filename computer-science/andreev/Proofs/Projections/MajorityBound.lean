import MajorityErrors
import BottomCount

namespace Andreev.Modular

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K] [Fintype K] [DecidableEq K]

/-- At least a quarter of the Boolean cube is misclassified. -/
theorem majority_bound {m d : ℕ} (hi : Fintype.card I = 2*m+1) (room : 16*(d+1)^2 ≤ m+1)
    {P : Finset I → K} (hp : Deg I K d P) :
    2^(2*m+1) ≤ 4 * (Finset.univ.filter (fun x => P x ≠ maj m x)).card := by
  have hd : d ≤ m := by nlinarith
  have he := majority_errors hi hd hp
  rw [← Fintype.card_subtype]
  exact (bottom_count hi room).trans (Nat.mul_le_mul_left _ he)

#print axioms majority_bound

end Andreev.Modular
