import OrbitTrace
import ReverseExponents

namespace Andreev.Subfield

open Polynomial Finset
open scoped BigOperators

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} (q : Extension F K r)

def Extension.last : Fin r := ⟨r-1, by have := q.length; omega⟩

noncomputable def Extension.response (c : Fin r → K) (z u : K) : K :=
  ∑ i : Fin r, c i * q.step i.val u * q.tr (z/u)

noncomputable def Extension.responsePoly (c : Fin r → K) (z : K) : K[X] :=
  ∑ i : Fin r, ∑ j : Fin r, C (c i * q.step j.val z) * X ^ reversePower (Fintype.card F) i j

theorem Extension.response_degree (c : Fin r → K) (z : K) :
    (q.responsePoly c z).natDegree ≤ 2*(Fintype.card F ^ (r-1) - 1) := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_C,zero_add,natDegree_X_pow]
  exact reversePower_le (Fintype.one_lt_card (α := F)) i j

#print axioms Extension.last
#print axioms Extension.response_degree

end Andreev.Subfield
