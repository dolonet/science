import OrbitField
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Subfield

open Finset Polynomial
open scoped BigOperators

variable {K V : Type} [Field K] [Fintype V] [DecidableEq V]

noncomputable def piece (x : V → K) (i : V) : K[X] :=
  ∏ j in univ.erase i, (X - C (x j))

noncomputable def slice (x : V → K) (d : V × V → K) (j : V) : K[X] :=
  ∑ i : V, C (d (i,j)) * piece x i

noncomputable def cleared (x : V → K) (d : V × V → K) (P : ℕ) : K[X] :=
  ∑ j : V, slice x d j * piece x j ^ P

theorem piece_degree (x : V → K) (i : V) :
    (piece x i).natDegree = Fintype.card V - 1 := by
  rw [piece, natDegree_prod _ _ (fun j _ => X_sub_C_ne_zero (x j))]
  simp [card_erase_of_mem]

theorem slice_degree (x : V → K) (d : V × V → K) (j : V) :
    (slice x d j).natDegree ≤ Fintype.card V - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  exact natDegree_mul_le.trans (by rw [piece_degree, natDegree_C, zero_add])

theorem cleared_degree (x : V → K) (d : V × V → K) (P : ℕ) :
    (cleared x d P).natDegree ≤ (P+1)*(Fintype.card V-1) := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  refine natDegree_mul_le.trans ?_
  rw [natDegree_pow,piece_degree, add_mul,one_mul, add_comm (P * _)]
  exact Nat.add_le_add_right (slice_degree _ _ _) _

#print axioms piece_degree
#print axioms slice_degree
#print axioms cleared_degree

end Andreev.Subfield
