import SignedRecovery

/-! Order the two polynomial roots by the actual anchor value. The
normalization is W(e) = 1. No choice of a generator for the labels is needed. -/

open Polynomial DG285.Sign

namespace Andreev.PowerTest

variable {E : Type*} [Field E]

/-- At the anchor there are exactly two possible orderings. Distinctness
of the values makes the polynomial ordering unique, even if they coincide
at other rows. -/
theorem order_at_anchor {W Z : E[X]} (r : Roots W Z) (e : E) (g : Eˣ)
    (hg : (g : E) ≠ ↑(g⁻¹ : Eˣ)) (hw : W.eval e = 1)
    (hz : Z.eval e = (g : E) + ↑(g⁻¹ : Eˣ)) :
    ∃! p : Roots W Z, p.first.eval e = (g : E) ∧ p.second.eval e = ↑(g⁻¹ : Eˣ) := by
  have hs : r.first.eval e + r.second.eval e = (g : E) + ↑(g⁻¹ : Eˣ) := by
    rw [← eval_add, r.sum_eq, hz]
  have hp : r.first.eval e * r.second.eval e = (g : E) * ↑(g⁻¹ : Eˣ) := by
    rw [← eval_mul, r.prod_eq, eval_pow, hw, one_pow, Units.mul_inv]
  obtain ⟨p, h₁, h₂⟩ : ∃ p : Roots W Z,
      p.first.eval e = (g : E) ∧ p.second.eval e = ↑(g⁻¹ : Eˣ) := by
    have hf : (r.first.eval e - (g : E)) * (r.first.eval e - ↑(g⁻¹ : Eˣ)) = 0 := by
      calc
        _ = r.first.eval e ^ 2 - ((g : E) + ↑(g⁻¹ : Eˣ)) * r.first.eval e +
            (g : E) * ↑(g⁻¹ : Eˣ) := by ring
        _ = 0 := by rw [← hs, ← hp]; ring
    rcases mul_eq_zero.mp hf with h | h
    · have ha := sub_eq_zero.mp h
      rw [ha] at hs
      exact ⟨r, ha, add_left_cancel hs⟩
    · have ha := sub_eq_zero.mp h
      rw [ha, add_comm (g : E)] at hs
      exact ⟨r.swap, add_left_cancel hs, ha⟩
  refine ⟨p, ⟨h₁, h₂⟩, ?_⟩
  rintro s ⟨hs₁, _⟩
  rcases p.eq_or_swap s with h | h
  · exact h
  · rw [h] at hs₁
    exact (hg (hs₁.symm.trans h₂)).elim

#print axioms order_at_anchor

end Andreev.PowerTest
