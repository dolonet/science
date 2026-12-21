import WidthMass
import ReadableTable
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.ListWidth

open Andreev.Network Andreev.Projection Polynomial

variable {K I : Type} [Field K] [Fintype K] [Fintype I] [Nonempty I] {k : ℕ}

theorem fitting_bound (s : K → Finset K) (f : I ↪ BoundedPolynomial K k)
    (fit : ∀ i x, (f i).val.eval x ∈ s x) :
    (∑ x : K, 1 / ((s x).card : ℝ)) ≤
      (k : ℝ) + ((Fintype.card K : ℝ) - k) / Fintype.card I := by
  classical
  refine inverse_widths s (fun x i => (f i).val.eval x) (fun x i => fit i x) ?_
  intro i j ne
  rw [Finset.card_filter_le_iff]
  intro S _ hs
  by_contra! h
  have bound : (k : WithBot ℕ) < S.card := by exact_mod_cast hs
  apply ne
  apply f.injective
  apply Subtype.ext
  exact eq_of_degrees_lt_of_eval_finset_eq S
    ((degree_le_of_natDegree_le (f i).property).trans_lt bound)
    ((degree_le_of_natDegree_le (f j).property).trans_lt bound)
    (fun x hx => (h x hx).symm)

def narrow (s : K → Finset K) (H : ℕ) : Finset K :=
  Finset.univ.filter (fun x => (s x).card ≤ H)

theorem narrow_bound (s : K → Finset K) (f : I ↪ BoundedPolynomial K k)
    (fit : ∀ i x, (f i).val.eval x ∈ s x) (H : ℕ) :
    ((narrow s H).card : ℝ) ≤
      H * ((k : ℝ) + ((Fintype.card K : ℝ) - k) / Fintype.card I) := by
  calc
    _ = ∑ _x ∈ narrow s H, (1 : ℝ) := by simp
    _ ≤ ∑ x ∈ narrow s H, (H : ℝ) * (1 / (s x).card) := by
      refine Finset.sum_le_sum (fun x hx => ?_)
      have hp : (0 : ℝ) < (s x).card := by
        exact_mod_cast Finset.card_pos.mpr ⟨_,fit (Classical.choice ‹Nonempty I›) x⟩
      rw [← mul_div_assoc, mul_one, le_div_iff hp, one_mul]
      exact_mod_cast (Finset.mem_filter.mp hx).2
    _ ≤ ∑ x : K, (H : ℝ) * (1 / (s x).card) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (fitting_bound s f fit) (by positivity)

#print axioms Andreev.ListWidth.fitting_bound
#print axioms Andreev.ListWidth.narrow_bound

end Andreev.ListWidth
