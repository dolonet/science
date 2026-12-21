import GreedyTrace

namespace Andreev.Two

open Andreev.Bit DG29.TransferBasis

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]
  (q : SquareField F K) {n : ℕ}

/-- The greedy directions give a nonsingular trace matrix over the base field. -/
theorem SquareField.dir_det {α : K} (hm : q.σ α ≠ α) (ht : α + q.σ α ≠ 0)
    (t den b : Fin n → K) (hb : ∀ i, b i ≠ 0) (hM : (powerRows t den).det ≠ 0) :
    Matrix.det (fun i j => q.tr ((b i * (q.directions α t den b i /
        q.σ (q.directions α t den b i))) * powerRows t den i j) :
      Matrix (Fin n) (Fin n) F) ≠ 0 := by
  let M := powerRows t den
  let A := q.traceRows t den b
  let B := q.traceRows t den (fun i => b i * (α / q.σ α))
  let R : Matrix (Fin n) (Fin n) F := fun i j =>
    q.tr ((b i * (q.directions α t den b i / q.σ (q.directions α t den b i))) * M i j)
  choose c d hrow using fun i => evaluationCombination q.σ q.tr q.tr_eq (hb i) (q.ratio hm ht)
  have hspan (i j : Fin n) : M i j = c i * A i j + d i * B i j := hrow i (M i j)
  have hdet := pick_correct A B M c d hspan hM
  have hmap : mixRows A B M n (pickRows A B M n) = (algebraMap F K).mapMatrix R := by
    ext i j
    by_cases h : pickRows A B M n i <;>
      simp [mixRows, R, A, B, M, traceRows, directions, i.isLt, h]
  rw [hmap, ← (algebraMap F K).map_det] at hdet
  change R.det ≠ 0
  intro hz
  exact hdet (by rw [hz, map_zero])

end Andreev.Two

#print axioms Andreev.Two.SquareField.dir_det
