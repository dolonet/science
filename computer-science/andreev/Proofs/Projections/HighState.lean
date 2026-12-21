import Andreev.Projection
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Cuts

open Polynomial
open scoped BigOperators

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Interpolate the values on the prefix and zero on all remaining rows. -/
noncomputable def piece (S : Finset K) (f : K → K) : Polynomial K :=
  Lagrange.interpolate Finset.univ id (fun x => if x ∈ S then f x else 0)

/-- The coefficients of the prefix interpolant above the cap. -/
noncomputable def state (k : ℕ) (S : Finset K) (f : K → K) :
    Fin (Fintype.card K - k - 1) → K :=
  fun i => (piece S f).coeff (k + 1 + i.val)

theorem piece_eval (S : Finset K) (f : K → K) (x : K) :
    (piece S f).eval x = if x ∈ S then f x else 0 :=
  Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => h) (Finset.mem_univ x)

private theorem piece_natDegree_le (S : Finset K) (f : K → K) :
    (piece S f).natDegree ≤ Fintype.card K - 1 := by
  apply natDegree_le_iff_degree_le.mpr
  simpa only [piece, Finset.card_univ] using
    (Lagrange.degree_interpolate_le
      (s := Finset.univ) (v := id) (fun x : K => if x ∈ S then f x else 0)
      (fun _ _ _ _ h => h))

theorem state_eq_iff (k : ℕ) (S : Finset K) (f g : K → K) :
    state k S f = state k S g ↔ (piece S f - piece S g).natDegree ≤ k := by
  rw [natDegree_le_iff_coeff_eq_zero]
  constructor
  · intro h n hn
    by_cases hcard : n < Fintype.card K
    · let i : Fin (Fintype.card K - k - 1) := ⟨n - (k + 1), by omega⟩
      have hi : k + 1 + i.val = n := by
        change k + 1 + (n - (k + 1)) = n
        omega
      have hc := congrFun h i
      change (piece S f).coeff (k + 1 + i.val) = (piece S g).coeff (k + 1 + i.val) at hc
      rw [hi] at hc
      rw [coeff_sub, sub_eq_zero.mpr hc]
    · have hlt : Fintype.card K - 1 < n := by
        have := Fintype.card_pos (α := K)
        omega
      rw [coeff_sub, coeff_eq_zero_of_natDegree_lt ((piece_natDegree_le S f).trans_lt hlt),
        coeff_eq_zero_of_natDegree_lt ((piece_natDegree_le S g).trans_lt hlt), sub_zero]
  · intro h
    funext i
    exact sub_eq_zero.mp (by simpa only [coeff_sub] using h (k + 1 + i.val) (by omega))

theorem state_eq_sum (k : ℕ) (S : Finset K) (f : K → K)
    (i : Fin (Fintype.card K - k - 1)) :
    state k S f i = ∑ x ∈ S, f x * (Lagrange.basis Finset.univ id x).coeff (k + 1 + i.val) := by
  simp only [state, piece, Lagrange.interpolate_apply, finset_sum_coeff, coeff_C_mul]
  rw [← Finset.sum_subset (Finset.subset_univ S) (fun x _ hx => by rw [if_neg hx, zero_mul])]
  exact Finset.sum_congr rfl fun x hx => by rw [if_pos hx]

end Andreev.Cuts

#print axioms Andreev.Cuts.piece_eval
#print axioms Andreev.Cuts.state_eq_iff
#print axioms Andreev.Cuts.state_eq_sum
