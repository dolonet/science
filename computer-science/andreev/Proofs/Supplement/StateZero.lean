import StateMass
import HighState
import FullProduct

namespace Andreev.RowState

open Polynomial Andreev.Projection Andreev.Cuts

variable {K : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

abbrev State (K : Type) [Fintype K] (k : ℕ) := Fin (Fintype.card K - k - 1) → K

noncomputable def contribution (k : ℕ) (x y : K) : State K k :=
  fun i => y * (Lagrange.basis Finset.univ id x).coeff (k+1+i.val)

theorem final_state (k : ℕ) (f : K → K) :
    (∑ i, contribution k i (f i)) = 0 ↔ (piece Finset.univ f).natDegree ≤ k := by
  have eq (g : K → K) : (∑ i, contribution k i (g i)) = state k Finset.univ g := by
    funext j
    rw [Finset.sum_apply,state_eq_sum]
    rfl
  have zero : state k Finset.univ (fun _ : K => 0) = 0 := by
    funext j
    simp [state_eq_sum]
  have piece_zero : piece Finset.univ (fun _ : K => 0) = 0 := by
    simp [piece]
  rw [eq,← zero,state_eq_iff,piece_zero,sub_zero]

theorem piece_of_polynomial (hk : k < Fintype.card K) (P : BoundedPolynomial K k) :
    piece Finset.univ P.val.eval = P.val := by
  have bound : (piece Finset.univ P.val.eval).degree < (Finset.univ : Finset K).card := by
    unfold piece
    exact Lagrange.degree_interpolate_lt _ (fun _ _ _ _ h => h)
  apply eq_of_degrees_lt_of_eval_finset_eq Finset.univ bound
    (degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (by simpa using P.property.trans_lt hk)))
  intro z _
  simp [piece_eval]

attribute [local instance] boundedPolynomialFintype

/-- The state-zero coefficient of the product is the full-length NW polynomial. -/
theorem nisanWigderson_state (R : Type) [CommSemiring R] (hk : k < Fintype.card K) :
    weights (contribution (K := K) k) (fun x y => MvPolynomial.X (x,y)) Finset.univ 0 =
      nisanWigderson K R k := by
  classical
  rw [expand,← Finset.sum_filter]
  unfold nisanWigderson
  symm
  apply Finset.sum_bij (fun p _ => p.val.eval)
  · intro p _
    rw [Finset.mem_filter,final_state,piece_of_polynomial hk]
    exact ⟨Finset.mem_univ _,p.property⟩
  · intro a _ b _ he
    exact boundedPolynomial_eval_injective k hk he
  · intro y hy
    have hc := (final_state k y).mp (Finset.mem_filter.mp hy).2
    exact ⟨⟨piece Finset.univ y,hc⟩,Finset.mem_univ _,funext fun z => by simp [piece_eval]⟩
  · intro p _
    rfl

#print axioms Andreev.RowState.final_state
#print axioms Andreev.RowState.piece_of_polynomial
#print axioms Andreev.RowState.nisanWigderson_state

end Andreev.RowState
