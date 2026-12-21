import OrderBound

namespace Andreev.Bit

open Polynomial Turing

/-- This covers requests with full operation tables and unary element indices. -/
theorem WordTime.orderPower {I : Type*} {A B : Type} [Fintype A] [Fintype B]
    {q : I → ℕ} {x : I → List A} {y : I → List B}
    (h : WordTime x y) (c d : ℕ) (size : ∀ i, (x i).length ≤ c * (q i)^d) :
    OrderTime q x y := by
  obtain ⟨m, fin, i, o, p, run⟩ := h.trans (WordTime.reverse y)
  refine ⟨m, fin, i, o, p.comp (C c * X^d), ?_⟩
  intro t
  obtain ⟨r⟩ := (run t).2
  rw [List.reverse_reverse] at r
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩⟩
  rw [eval_comp, eval_mul, eval_C, eval_pow, eval_X]
  exact poly_eval_mono p (size t)

#print axioms WordTime.orderPower

end Andreev.Bit
