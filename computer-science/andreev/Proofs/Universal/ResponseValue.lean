import TraceResponse

namespace Andreev.Subfield

open Polynomial Finset
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

theorem Extension.response_value (c : Fin r → K) (z : K) {u : K} (hu : u ≠ 0) :
    (q.responsePoly c z).eval (u⁻¹) =
      (u⁻¹) ^ (Fintype.card F ^ (r - 1) - 1) * q.response c z u := by
  simp only [Extension.responsePoly, Extension.response, Extension.tr, eval_finset_sum,
    eval_mul, eval_C, eval_pow, eval_X, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  rw [map_div₀]
  simp only [q.step_apply, q.iter]
  rw [reversePower_eval (Fintype.one_lt_card (α := F)) hu]
  ring

end Andreev.Subfield

#print axioms Andreev.Subfield.Extension.response_value
