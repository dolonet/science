import SliceDetect
import SliceDivides

namespace Andreev.Subfield

open Polynomial

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]
  {x : V → K} {d : V × V → K} {P : ℕ}

theorem cleared_ne (hx : Function.Injective x) (hd : d ≠ 0)
    (hp : 0 < P) (fit : Fintype.card V ≤ P) : cleared x d P ≠ 0 := by
  intro h
  have zero (j : V) : slice x d j = 0 := by
    by_contra hn
    have le := (natDegree_le_of_dvd (slice_divides hx h j) hn).trans (slice_degree _ _ _)
    rw [natDegree_pow, natDegree_X_sub_C, mul_one] at le
    omega
  exact hd (funext fun ⟨i,j⟩ => slice_detect hx (zero j) i)

#print axioms cleared_ne

end Andreev.Subfield
