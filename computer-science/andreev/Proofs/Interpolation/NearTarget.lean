import FieldSelection
import WitnessClasses

namespace Andreev.Bit

def nearTarget (B C d s : ℕ) := (2+B+C*s)^d

theorem nearTarget_le {B C d s : ℕ} (hd : 1 ≤ d) :
    2+B+C*s ≤ nearTarget B C d s :=
  Nat.le_self_pow (by omega) _

theorem nearTarget_time {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s : I → ℕ}
    (B C d : ℕ) (size : WordTime x (fun i => marks (s i))) :
    WordTime x (fun i => marks (nearTarget B C d (s i))) := by
  have base := (WordTime.fixed x (marks (2+B))).add ((WordTime.fixed x (marks C)).mul size)
  simpa only [nearTarget, Polynomial.eval_pow, Polynomial.eval_X] using
    base.poly (Polynomial.X ^ d)

#print axioms nearTarget_le
#print axioms nearTarget_time

end Andreev.Bit
