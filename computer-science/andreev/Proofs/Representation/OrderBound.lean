import InverseMachine

namespace Andreev.Bit

open Polynomial Turing

/-- A fixed machine writes the output word in order within a polynomial
bound in the parameter `q`. -/
def OrderTime {I : Type*} {A B : Type} (q : I → ℕ)
    (x : I → List A) (y : I → List B) : Prop :=
  ∃ (m : FinTM2) (_ : ∀ k, Fintype (m.Γ k))
    (i : A ≃ m.Γ m.k₀) (o : B ≃ m.Γ m.k₁) (p : Polynomial ℕ),
      ∀ t, Nonempty (TM2OutputsInTime m ((x t).map i)
        (some ((y t).map o)) (p.eval (q t)))

/-- Reverse the stacked output and compose the time bound with the
quadratic bound on input length. -/
theorem WordTime.orderTime {I : Type*} {A B : Type} [Fintype A] [Fintype B]
    {q : I → ℕ} {x : I → List A} {y : I → List B}
    (h : WordTime x y) (c : ℕ) (size : ∀ i, (x i).length ≤ c * (q i)^2) :
    OrderTime q x y := by
  obtain ⟨m, fin, i, o, p, run⟩ := h.trans (WordTime.reverse y)
  refine ⟨m, fin, i, o, p.comp (C c * X^2), ?_⟩
  intro t
  obtain ⟨r⟩ := (run t).2
  rw [List.reverse_reverse] at r
  refine ⟨⟨r.toEvalsTo, r.steps_le_m.trans ?_⟩⟩
  rw [eval_comp, eval_mul, eval_C, eval_pow, eval_X]
  exact poly_eval_mono p (size t)

#print axioms OrderTime
#print axioms WordTime.orderTime

end Andreev.Bit
