import PickCorrect
import QuadraticTraceTime

namespace Andreev.Two

open Andreev.Bit

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
  (q : SquareField F K) {n : ℕ}

noncomputable def powerRows (t den : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => t i ^ j.val / den i

noncomputable def SquareField.traceRows (t den b : Fin n → K) : Matrix (Fin n) (Fin n) K :=
  fun i j => algebraMap F K (q.tr (b i * powerRows t den i j))

noncomputable def SquareField.directions (α : K) (t den b : Fin n → K) : Fin n → K := by
  classical
  exact fun i => if pickRows (q.traceRows t den b)
    (q.traceRows t den (fun a => b a * (α / q.σ α))) (powerRows t den) n i then α else 1

theorem SquareField.dir_ne {α : K} (ha : α ≠ 0) (t den b : Fin n → K) (i : Fin n) :
    q.directions α t den b i ≠ 0 := by
  unfold directions
  split <;> simp [ha]

#print axioms powerRows
#print axioms SquareField.traceRows
#print axioms SquareField.directions
#print axioms SquareField.dir_ne

end Andreev.Two
