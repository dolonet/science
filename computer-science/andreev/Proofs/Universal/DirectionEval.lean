import SiteFactors

namespace Andreev.Subfield

open Finset Polynomial
open scoped BigOperators

variable {K V F : Type} [Field K] [Fintype V] [DecidableEq V]

noncomputable def direction (x : V → K) (w t : K) (ij : V × V) : K :=
  1 / ((x ij.1 - w) * (t - x ij.2))

private theorem product_piece (x : V → K) (w : K) (i : V) :
    (∏ k : V, (w - x k)) = (piece x i).eval w * (w - x i) := by
  simp only [piece, eval_prod, eval_sub, eval_X, eval_C]
  exact (prod_erase_mul _ (fun j => w - x j) (mem_univ i)).symm

variable [Field F] [Algebra F K] [Fintype F] [Fintype K] {r : ℕ} (q : Extension F K r)

theorem Extension.direction_eval (x : V → K) (fix : ∀ i, q.σ (x i) = x i)
    (d : V × V → K) {w : K} (hw : q.Full w) :
    (cleared x d (Fintype.card F)).eval w =
      -(∏ i : V, (w - x i)) * (∏ i : V, (w - x i)) ^ Fintype.card F *
        ∑ j : V, ∑ i : V, d (i,j) * direction x w (q.σ w) (i,j) := by
  have away (i : V) : x i ≠ w := fun h =>
    hw.moved (by rw [← h, fix])
  simp only [cleared, slice, eval_finset_sum, eval_mul, eval_C, eval_pow,
    Finset.sum_mul, Finset.mul_sum]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro i _
  have ht : q.σ w - x j ≠ 0 := sub_ne_zero.mpr fun h =>
    away j (q.σ.injective ((fix j).trans h.symm))
  have hs : x i - w ≠ 0 := sub_ne_zero.mpr (away i)
  have he : (∏ k : V, (w - x k)) ^ Fintype.card F =
      (piece x j).eval w ^ Fintype.card F * (q.σ w - x j) := by
    rw [← q.frob, product_piece x w j, map_mul, map_sub, fix, q.frob ((piece x j).eval w)]
  rw [he, product_piece x w i]
  simp only [direction]
  field_simp [hs, ht]
  ring

#print axioms Extension.direction_eval

end Andreev.Subfield
