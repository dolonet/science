import TransferBasis
import SolveTime

namespace Andreev.Bit

open Matrix

variable {K : Type} [Field K] {n : ℕ}

noncomputable def mixRows (A B M : Matrix (Fin n) (Fin n) K)
    (k : ℕ) (s : Fin n → Prop) : Matrix (Fin n) (Fin n) K := by
  classical
  exact fun i j => if i.val < k then (if s i then B i j else A i j) else M i j

/-- Each new row defaults to the first option. Use the second only if the
first would make the mixed matrix singular. -/
noncomputable def pickRows (A B M : Matrix (Fin n) (Fin n) K) : ℕ → Fin n → Prop
  | 0 => fun _ => False
  | k+1 => fun i =>
    if i.val = k then (mixRows A B M (k+1) (pickRows A B M k)).det = 0 else pickRows A B M k i

#print axioms mixRows
#print axioms pickRows

end Andreev.Bit
