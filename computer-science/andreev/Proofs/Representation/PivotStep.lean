import FieldArithmetic

namespace Andreev.Bit

open Matrix

variable {R C K : Type} [Field K] [Fintype R] [Fintype C]

noncomputable def residual (A : Matrix R C K) (L : Matrix C R K) (b : R → K) : R → K :=
  b - A *ᵥ (L *ᵥ b)

noncomputable def correction (A : Matrix R C K) (L : Matrix C R K) (c : C) (r : R) :
    Matrix C R K := by
  classical
  let col := fun i => A i c
  exact Matrix.of fun j i => L j i +
    ((if j = c then 1 else 0) - (L *ᵥ col) j) *
    ((if r = i then 1 else 0) - (A * L) r i) / residual A L col r

noncomputable def pivotStep (e : Numbering R) (A : Matrix R C K) (L : Matrix C R K)
    (c : C) : Matrix C R K := by
  classical
  let test := fun r => residual A L (fun i => A i c) r ≠ 0
  exact if h : ∃ r, test r then correction A L c (e.first test h) else L

noncomputable def pivotRun (e : Numbering R) (f : Numbering C) (A : Matrix R C K) :
    ℕ → Matrix C R K
  | 0 => 0
  | n+1 => if h : n < f.size then pivotStep e A (pivotRun e f A n) (f.elem ⟨n,h⟩)
    else pivotRun e f A n

noncomputable def pivotMatrix (e : Numbering R) (f : Numbering C) (A : Matrix R C K) :
    Matrix C R K := pivotRun e f A f.size

#print axioms residual
#print axioms correction
#print axioms pivotStep
#print axioms pivotRun
#print axioms pivotMatrix

end Andreev.Bit
