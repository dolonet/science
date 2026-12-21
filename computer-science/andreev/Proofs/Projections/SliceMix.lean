import SlicedWord

namespace Andreev.Cuts

open Andreev.Projection

variable {V L : Type} [Fintype V] [DecidableEq V] [DecidableEq L]

theorem slice_mix (x y z : V → L) (I J : Finset V)
    (h : slice I x + slice Jᶜ y = inputExponent z) :
    I = J ∧ z = I.piecewise x y := by
  have point (i : V) (a : L) :
      (if i ∈ I ∧ x i = a then 1 else 0) +
        (if i ∉ J ∧ y i = a then 1 else 0) =
        (if z i = a then 1 else 0) := by
    simpa only [Finsupp.add_apply, slice_apply, inputExponent_apply, Finset.mem_compl]
      using congrArg (fun e : V × L →₀ ℕ => e (i, a)) h
  have left (i : V) (hi : i ∈ I) : z i = x i := by
    by_contra ne
    have hx := point i (x i)
    simp [hi, ne] at hx
  have right (i : V) (hj : i ∉ J) : z i = y i := by
    by_contra ne
    have hy := point i (y i)
    simp [hj, ne] at hy
  have parts : I = J := by
    ext i
    by_cases hi : i ∈ I <;> by_cases hj : i ∈ J
    · simp [hi, hj]
    · have hx := point i (x i)
      have hzx := left i hi
      have hzy := right i hj
      simp [hi, hj, hzx, hzy.symm.trans hzx] at hx
    · have hz := point i (z i)
      simp [hi, hj] at hz
    · simp [hi, hj]
  refine ⟨parts, funext fun i => ?_⟩
  subst J
  by_cases hi : i ∈ I
  · simpa [hi, Finset.piecewise] using left i hi
  · simpa [hi, Finset.piecewise] using right i hi

#print axioms Andreev.Cuts.slice_mix

end Andreev.Cuts
