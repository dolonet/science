import TraceResponse

namespace Andreev.Subfield

open Polynomial Finset
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

theorem Extension.response_zero (c : Fin r → K) (z : K) :
    (q.responsePoly c z).eval 0 = c q.last * z := by
  let first : Fin r := ⟨0, by have := q.length; omega⟩
  have hp := Fintype.one_lt_card (α := F)
  have exponent_zero (i j : Fin r) :
      reversePower (Fintype.card F) i j = 0 ↔ i = q.last ∧ j = first := by
    rw [reversePower_zero hp]
    exact ⟨fun ⟨hi, hj⟩ => ⟨Fin.ext hi, Fin.ext hj⟩,
      fun ⟨hi, hj⟩ => ⟨congrArg Fin.val hi, congrArg Fin.val hj⟩⟩
  simp only [Extension.responsePoly, eval_finset_sum, eval_mul, eval_C, eval_pow, eval_X]
  rw [sum_eq_single_of_mem q.last (mem_univ _)]
  · rw [sum_eq_single_of_mem first (mem_univ _)]
    · rw [(exponent_zero q.last first).2 ⟨rfl, rfl⟩, pow_zero, mul_one]
      rfl
    · intro j _ hj
      rw [zero_pow (fun h => hj ((exponent_zero q.last j).1 h).2), mul_zero]
  · intro i _ hi
    apply sum_eq_zero
    intro j _
    rw [zero_pow (fun h => hi ((exponent_zero i j).1 h).1), mul_zero]

end Andreev.Subfield

#print axioms Andreev.Subfield.Extension.response_zero
