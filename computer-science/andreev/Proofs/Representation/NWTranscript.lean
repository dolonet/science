import NWTypes

namespace DG29.NW
open Andreev.Projection
open scoped BigOperators Classical

variable (K : Type) [Field K] (k : ℕ)

private def prefixValue (p : Polynomial K) (x : K) (j : Fin (k + 2)) : K :=
  ∑ i ∈ Finset.range j.val, p.coeff i * x ^ i

private def transcript (p : BoundedPolynomial K k) : Witness K k
  | .inl i => p.val.coeff i
  | .inr (x, j) => prefixValue K k p.val x j

private theorem transcript_valid (p : BoundedPolynomial K k) :
    Valid K k (transcript K k p) := by
  constructor
  · intro _
    simp [transcript, prefixValue]
  · intro x i
    change (∑ j ∈ Finset.range (i.val + 1), p.val.coeff j * x ^ j) =
      (∑ j ∈ Finset.range i.val, p.val.coeff j * x ^ j) + p.val.coeff i.val * x ^ i.val
    exact Finset.sum_range_succ _ _

private noncomputable def decode (w : Witness K k) : BoundedPolynomial K k :=
  (boundedPolynomialEquiv k).symm (fun i => w (.inl i))

private theorem decode_coeff (w : Witness K k) (i : Fin (k + 1)) :
    (decode K k w).val.coeff i.val = w (.inl i) := by
  exact congrFun ((boundedPolynomialEquiv k).apply_symm_apply (fun j => w (.inl j))) i

private theorem state_eq_prefix (w : Witness K k) (h : Valid K k w)
    (x : K) (j : Fin (k + 2)) :
    w (.inr (x, j)) = prefixValue K k (decode K k w).val x j := by
  induction j using Fin.induction with
  | zero => simpa [prefixValue] using h.1 x
  | succ i ih =>
    rw [h.2 x i, ih, ← decode_coeff K k w i]
    exact (Finset.sum_range_succ _ _).symm

/-- All valid witnesses are uniquely determined by the coefficients.
There is one such witness for each bounded polynomial. -/
noncomputable def transcriptEquiv :
    BoundedPolynomial K k ≃ {w : Witness K k // Valid K k w} where
  toFun p := ⟨transcript K k p, transcript_valid K k p⟩
  invFun w := decode K k w.val
  left_inv p := (boundedPolynomialEquiv k).symm_apply_apply p
  right_inv w := by
    apply Subtype.ext
    funext j
    cases j with
    | inl i => exact decode_coeff K k w.val i
    | inr j => exact (state_eq_prefix K k w.val w.property j.1 j.2).symm

variable [Fintype K] (R : Type) [CommSemiring R]

private theorem output_transcript (p : BoundedPolynomial K k) :
    output K k R (transcriptEquiv K k p).val =
      ∏ x : K, MvPolynomial.X (R := R) (x, p.val.eval x) := by
  apply Finset.prod_congr rfl
  intro x _
  change MvPolynomial.X (x, prefixValue K k p.val x (Fin.last (k + 1))) = _
  rw [prefixValue, Fin.val_last, ← Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le p.property)]

attribute [local instance] boundedPolynomialFintype

theorem transcript_identity :
    (∑ w : Witness K k, if Valid K k w then output K k R w else 0) =
      nisanWigderson K R k := by
  classical
  rw [← Finset.sum_filter, nisanWigderson]
  rw [Finset.sum_subtype (p := Valid K k) _ (fun w => by simp)]
  exact Fintype.sum_equiv (transcriptEquiv K k).symm
    (fun w => output K k R w.val) _ (fun w => by
      simpa only [Equiv.apply_symm_apply] using output_transcript K k R ((transcriptEquiv K k).symm w))

#print axioms transcriptEquiv
#print axioms transcript_identity

end DG29.NW
