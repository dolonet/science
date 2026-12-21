import Andreev.Projection
import Mathlib.LinearAlgebra.Lagrange

open scoped BigOperators

namespace Andreev.FullRows

open Andreev.Projection

variable {K : Type*} [Field K] [Fintype K]

/-- At the full cap, evaluation and Lagrange interpolation are inverse maps. -/
noncomputable def fullCapEvalEquiv :
    BoundedPolynomial K (Fintype.card K - 1) ≃ (K → K) := by
  classical
  have hid : Set.InjOn (id : K → K) (↑(Finset.univ : Finset K)) :=
    fun _ _ _ _ h => h
  let interpolate : (K → K) → BoundedPolynomial K (Fintype.card K - 1) :=
    fun values => ⟨Lagrange.interpolate Finset.univ id values, by
      apply Polynomial.natDegree_le_of_degree_le
      simpa only [Finset.card_univ] using Lagrange.degree_interpolate_le values hid⟩
  have heval (values : K → K) (x : K) :
      (interpolate values).val.eval x = values x :=
    Lagrange.eval_interpolate_at_node values hid (Finset.mem_univ x)
  exact {
    toFun := fun p => p.val.eval
    invFun := interpolate
    left_inv := fun p => boundedPolynomial_eval_injective _
      (Nat.sub_lt Fintype.card_pos Nat.zero_lt_one) (funext (heval p.val.eval))
    right_inv := fun values => funext (heval values) }

@[simp] theorem fullCapEvalEquiv_apply
    (p : BoundedPolynomial K (Fintype.card K - 1)) (x : K) :
    fullCapEvalEquiv p x = p.val.eval x := rfl

attribute [local instance] boundedPolynomialFintype

/-- At the full cap, each row contributes an independent sum of cell variables. -/
theorem nisanWigderson_fullCap (K R : Type*) [Field K] [Fintype K] [CommSemiring R] :
    nisanWigderson K R (Fintype.card K - 1) =
      ∏ x : K, ∑ y : K, (MvPolynomial.X (x, y) : MvPolynomial (K × K) R) := by
  classical
  unfold nisanWigderson
  calc
    _ = ∑ values : K → K, ∏ x : K, MvPolynomial.X (x, values x) := by
      apply Fintype.sum_equiv (fullCapEvalEquiv (K := K))
      intro p
      rfl
    _ = _ := by
      symm
      simpa only [Finset.univ_pi_univ, Finset.mem_univ, dif_pos] using
        Finset.prod_univ_sum (fun _ : K => Finset.univ)
          (fun x y : K => (MvPolynomial.X (x, y) : MvPolynomial (K × K) R))

/-- The row-list constraints at the full cap factor as a dependent product. -/
theorem natCard_fitting_fullCap (S : K → Finset K) :
    Nat.card {p : BoundedPolynomial K (Fintype.card K - 1) //
        ∀ x, p.val.eval x ∈ S x} = ∏ x, (S x).card := by
  classical
  let e : {p : BoundedPolynomial K (Fintype.card K - 1) //
      ∀ x, p.val.eval x ∈ S x} ≃ (∀ x, S x) := {
    toFun := fun p x => ⟨p.val.val.eval x, p.property x⟩
    invFun := fun values => ⟨fullCapEvalEquiv.symm (fun x => (values x).val), by
      intro x
      change fullCapEvalEquiv (fullCapEvalEquiv.symm _) x ∈ S x
      rw [Equiv.apply_symm_apply]
      exact (values x).property⟩
    left_inv := fun p => Subtype.ext (fullCapEvalEquiv.symm_apply_apply p.val)
    right_inv := fun values => by
      funext x
      apply Subtype.ext
      change fullCapEvalEquiv (fullCapEvalEquiv.symm _) x = (values x).val
      rw [Equiv.apply_symm_apply] }
  rw [Nat.card_congr e, Nat.card_pi]
  simp only [Nat.card_eq_fintype_card, Fintype.card_coe]

end Andreev.FullRows

#print axioms Andreev.FullRows.fullCapEvalEquiv
#print axioms Andreev.FullRows.nisanWigderson_fullCap
#print axioms Andreev.FullRows.natCard_fitting_fullCap
