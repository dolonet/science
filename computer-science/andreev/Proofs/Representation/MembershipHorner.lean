import Andreev.Projection

/-! Canonical Horner certificates for degree-bounded polynomials. -/

open scoped BigOperators
open Andreev.Projection (BoundedPolynomial boundedPolynomialEquiv boundedPolynomialFintype)

namespace DG285.Membership

variable {K : Type*} [Field K] {k : ℕ}

abbrev Slot (A : Type*) (k : ℕ) := Fin (k + 1) ⊕ (A × Fin (k + 2))

def Horner (w : Slot K k → K) : Prop :=
  (∀ x, w (.inr (x, Fin.last (k + 1))) = 0) ∧
  (∀ x (i : Fin (k + 1)), w (.inr (x, i.castSucc)) =
    w (.inl i) + x * w (.inr (x, i.succ)))

private def suffix (p : Polynomial K) (x : K) (j : Fin (k + 2)) : K :=
  ∑ r ∈ Finset.range (k + 1 - j.val), p.coeff (j.val + r) * x ^ r

private theorem suffix_last (p : Polynomial K) (x : K) :
    suffix p x (Fin.last (k + 1)) = 0 := by
  simp [suffix]

private theorem suffix_step (p : Polynomial K) (x : K) (i : Fin (k + 1)) :
    suffix p x i.castSucc = p.coeff i.val + x * suffix p x i.succ := by
  have count : k + 1 - i.val = (k + 1 - (i.val + 1)) + 1 := by
    have := i.isLt
    omega
  unfold suffix
  change (∑ r ∈ Finset.range (k + 1 - i.val), p.coeff (i.val + r) * x ^ r) =
    p.coeff i.val + x * ∑ r ∈ Finset.range (k + 1 - (i.val + 1)), p.coeff (i.val + 1 + r) * x ^ r
  rw [count, Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, mul_one, Nat.add_zero]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  rw [pow_succ, ← mul_assoc, mul_comm x, Nat.add_left_comm i.val r 1, Nat.add_comm r (i.val + 1)]

private theorem suffix_zero (p : BoundedPolynomial K k) (x : K) :
    suffix p.val x (0 : Fin (k + 2)) = p.val.eval x := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le p.property)]
  simp [suffix]

def transcript (p : BoundedPolynomial K k) : Slot K k → K
  | .inl i => p.val.coeff i.val
  | .inr (x, j) => suffix p.val x j

theorem transcript_horner (p : BoundedPolynomial K k) : Horner (transcript p) :=
  ⟨suffix_last p.val, suffix_step p.val⟩

theorem transcript_eval (p : BoundedPolynomial K k) (x : K) :
    transcript p (.inr (x, 0)) = p.val.eval x :=
  suffix_zero p x

private noncomputable def polynomialOf (w : Slot K k → K) : BoundedPolynomial K k :=
  (boundedPolynomialEquiv k).symm (fun i => w (.inl i))

private theorem polynomialOf_coeff (w : Slot K k → K) (i : Fin (k + 1)) :
    (polynomialOf w).val.coeff i.val = w (.inl i) :=
  congrFun ((boundedPolynomialEquiv k).apply_symm_apply (fun j => w (.inl j))) i

/-- Each complete valid arithmetic transcript occurs once. -/
noncomputable def hornerEquiv : BoundedPolynomial K k ≃ {w : Slot K k → K // Horner w} where
  toFun p := ⟨transcript p, transcript_horner p⟩
  invFun w := polynomialOf w.val
  left_inv p := (boundedPolynomialEquiv k).symm_apply_apply p
  right_inv w := by
    apply Subtype.ext
    funext slot
    rcases slot with i | ⟨x, i⟩
    · exact polynomialOf_coeff w.val i
    · change suffix (polynomialOf w.val).val x i = w.val (.inr (x, i))
      induction i using Fin.reverseInduction with
      | last => rw [suffix_last, w.property.1]
      | cast i ih => rw [suffix_step, ih, polynomialOf_coeff, w.property.2]

#print axioms transcript_horner
#print axioms transcript_eval
#print axioms hornerEquiv

end DG285.Membership
