import PrimeConclusion
import MatrixMembership

namespace Andreev.Bit

open scoped BigOperators
open Andreev.Projection DG285.Membership.FieldInput

attribute [local instance] boundedPolynomialFintype

/-- Boolean cell weights keep exactly the polynomial graphs that fit the table. -/
theorem nisanWigderson_eval_bool (K : Type*) [Field K] [Fintype K]
    (R : Type*) [Field R] (k : ℕ) (M : K → K → Bool) :
    MvPolynomial.eval (fun a : K × K => if M a.1 a.2 then (1 : R) else 0)
      (nisanWigderson K R k) =
        (Nat.card {g : BoundedPolynomial K k // ∀ x, M x (g.val.eval x) = true} : R) := by
  classical
  let fits (g : BoundedPolynomial K k) : Prop := ∀ x, M x (g.val.eval x) = true
  have product_eq (g : BoundedPolynomial K k) :
      (∏ x : K, if M x (g.val.eval x) then (1 : R) else 0) = if fits g then 1 else 0 := by
    by_cases h : fits g
    · simp [if_pos h, show ∀ x, M x (g.val.eval x) = true from h]
    · obtain ⟨x, hx⟩ : ∃ x, M x (g.val.eval x) ≠ true := not_forall.mp h
      rw [if_neg h]
      exact Finset.prod_eq_zero (Finset.mem_univ x) (if_neg hx)
  simp only [nisanWigderson, map_sum, map_prod, MvPolynomial.eval_X, product_eq]
  rw [Finset.sum_boole]
  congr 1
  letI : Fintype {g // fits g} := Fintype.ofFinite _
  change (Finset.univ.filter fits).card = Nat.card {g // fits g}
  rw [Nat.card_eq_fintype_card]
  exact (Fintype.card_of_subtype _ (fun g => by simp)).symm

/-- Boolean evaluation in the residue field's canonical matrix numbering. -/
theorem MatrixData.nw_eval (t : MatrixData) [Fact (Irreducible t.f)]
    {u : FieldScope} (good : u.includes false t.raw) (k : ℕ → ℕ) (R : Type) [Field R] :
    letI := residueFintype t.f t.hm
    MvPolynomial.eval
      (fun a : AdjoinRoot t.f × AdjoinRoot t.f =>
        if t.M (finProdFinEquiv ((index t.f t.hm).symm a.1, (index t.f t.hm).symm a.2))
        then (1 : R) else 0)
      (nisanWigderson (AdjoinRoot t.f) R (k (Q t.f))) =
        (matrixCount u false k t.raw.serialize : R) := by
  letI := residueFintype t.f t.hm
  let e := index t.f t.hm
  let cells (x y : AdjoinRoot t.f) := t.M (finProdFinEquiv (e.symm x, e.symm y))
  rw [nisanWigderson_eval_bool (AdjoinRoot t.f) R (k (Q t.f)) cells,
    MatrixData.count_eq t good]
  congr 1
  apply Nat.card_congr
  apply Equiv.subtypeEquivRight
  intro g
  simp only [Eligible, Bool.false_eq_true, false_implies, and_true, FitsMatrix]
  constructor
  · intro h i
    simpa only [cells, e.symm_apply_apply] using h (e i)
  · intro h x
    simpa only [cells, e.apply_symm_apply] using h (e.symm x)

#print axioms nisanWigderson_eval_bool
#print axioms MatrixData.nw_eval

end Andreev.Bit
