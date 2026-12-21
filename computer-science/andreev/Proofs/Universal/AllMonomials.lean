import TraceControls

open DG29.TraceControls Polynomial
open scoped BigOperators

namespace Andreev.Two

/-- A monomial with any coefficient and exponent below the degree bound. -/
noncomputable def allMono (K : Type) [Field K] (n : ℕ) (c : Fin n × K) : Poly K n :=
  ⟨monomial c.1.val c.2, mem_degreeLT.mpr
    ((degree_monomial_le _ _).trans_lt (WithBot.coe_lt_coe.mpr c.1.isLt))⟩

variable (K : Type) [Field K]

theorem allMono_eval (n : ℕ) (c : Fin n × K) (z : K) :
    (allMono K n c).val.eval z = c.2 * z ^ c.1.val :=
  eval_monomial

theorem allMono_span [Algebra Bit K] (n : ℕ) :
    Submodule.span Bit (Set.range (allMono K n)) = ⊤ := by
  refine top_unique fun p _ => ?_
  let terms : Fin n → Poly K n := fun i =>
    allMono K n (i, degreeLTEquiv K n p i)
  have heq : ∑ i, terms i = p := by
    calc
      ∑ i, terms i = (degreeLTEquiv K n).symm (degreeLTEquiv K n p) := by
        apply Subtype.val_injective
        rw [Submodule.coe_sum]
        rfl
      _ = p := (degreeLTEquiv K n).symm_apply_apply p
  rw [← heq]
  exact Submodule.sum_mem _ fun i _ =>
    Submodule.subset_span ⟨(i, degreeLTEquiv K n p i), rfl⟩

#print axioms Andreev.Two.allMono_eval
#print axioms Andreev.Two.allMono_span

end Andreev.Two
