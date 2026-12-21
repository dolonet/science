import BuildStorage
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Trace.Jump

open Polynomial Finset
open scoped BigOperators

/-- Adding the node polynomial gives a monic representative of `monicValue`. -/
theorem monic_value_polynomial {K T : Type} [Field K] [Fintype T] [Nonempty T]
    (x v : T → K) :
    ∃ S : K[X], S.Monic ∧ S.natDegree = Fintype.card T ∧
      ∀ a, S.eval a = monicValue x v a := by
  classical
  let factor (t : T) : K[X] := X - Polynomial.C (x t)
  let N := ∏ t, factor t
  let P (t : T) := ∏ u in univ.erase t, factor u
  let term (t : T) := Polynomial.C (v t / (P t).eval (x t)) * P t
  let L := ∑ t, term t
  have factor_monic (t : T) : (factor t).Monic := monic_X_sub_C _
  have factor_deg (t : T) : (factor t).natDegree = 1 := natDegree_X_sub_C _
  have N_monic : N.Monic := monic_prod_of_monic _ _ fun t _ => factor_monic t
  have N_deg : N.natDegree = Fintype.card T := by
    change (∏ t, factor t).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun t _ => factor_monic t)]
    simp [factor_deg]
  have P_deg (t : T) : (P t).natDegree = Fintype.card T - 1 := by
    change (∏ u in univ.erase t, factor u).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun u _ => factor_monic u)]
    simp [factor_deg, card_erase_of_mem (mem_univ t)]
  have L_deg : L.natDegree < N.natDegree := by
    have hL : L.natDegree ≤ Fintype.card T - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro t _
      exact (natDegree_C_mul_le _ _).trans (P_deg t).le
    rw [N_deg]
    exact hL.trans_lt (Nat.sub_lt Fintype.card_pos (by decide))
  refine ⟨N + L, ?_, ?_, ?_⟩
  · exact (leadingCoeff_add_of_degree_lt' (degree_lt_degree L_deg)).trans N_monic
  · exact (natDegree_add_eq_left_of_natDegree_lt L_deg).trans N_deg
  · intro a
    have eval_P (t : T) (b : K) : (P t).eval b = ∏ u in univ.erase t, (b - x u) := by
      change (∏ u in univ.erase t, factor u).eval b = _
      rw [eval_prod]
      simp [factor]
    change (N + ∑ t, term t).eval a = _
    rw [eval_add, eval_finset_sum, show N = ∏ t, factor t from rfl, eval_prod]
    simp [monicValue, factor, term, eval_P]

/-- Below the field order, the storage values determine the monic polynomial. -/
theorem storage_monic {K I T : Type} [Field K] [Fintype K] [Fintype I] [Fintype T] [Nonempty T]
    {Q B : I → K[X]} {M C : K[X]} (st : Storage Q B M C (Fintype.card T))
    (hc : C.natDegree < Fintype.card K)
    (x : T → K) (W : I → K[X]) (mn : ∀ a, M.eval a ≠ 0)
    (ratio : ∀ i a, (B i).eval a / M.eval a = (W i).eval a / (Q i).eval a)
    (value : ∀ a, C.eval a = M.eval a *
      (monicValue x (fun t => 1 - ∑ i, (W i).eval (x t) / (Q i).eval (x t)) a +
        ∑ i, (W i).eval a / (Q i).eval a)) : C.Monic := by
  classical
  obtain ⟨S, hS_mon, hS_deg, hS_eval⟩ :=
    monic_value_polynomial x (fun t => 1 - ∑ i, (W i).eval (x t) / (Q i).eval (x t))
  have hM_mon : M.Monic := by
    rw [st.product]
    exact monic_prod_of_monic _ _ fun i _ => st.monic i
  have hMS_deg : (M * S).natDegree = M.natDegree + Fintype.card T := by
    rw [hM_mon.natDegree_mul hS_mon, hS_deg]
  have hsum : (∑ i, B i).natDegree < (M * S).natDegree := by
    rw [hMS_deg]
    exact (natDegree_sum_le_of_forall_le _ _ fun i _ => (st.lower i).le).trans_lt
      (Nat.lt_add_of_pos_right Fintype.card_pos)
  have hdeg : (M * S + ∑ i, B i).natDegree = C.natDegree := by
    rw [natDegree_add_eq_left_of_natDegree_lt hsum, hMS_deg, st.mdeg, st.cdeg]
  have hEq : C = M * S + ∑ i, B i := by
    apply eq_of_degrees_lt_of_eval_finset_eq (univ : Finset K)
    · rw [card_univ]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr hc)
    · rw [card_univ]
      exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (hdeg ▸ hc))
    · intro a _
      have hB (i : I) : (B i).eval a = M.eval a * ((W i).eval a / (Q i).eval a) := by
        rw [mul_comm]
        exact (div_eq_iff (mn a)).mp (ratio i a)
      rw [value, eval_add, eval_mul, hS_eval, eval_finset_sum]
      simp_rw [hB]
      rw [← mul_sum, ← mul_add]
  rw [hEq]
  exact (leadingCoeff_add_of_degree_lt' (degree_lt_degree hsum)).trans (hM_mon.mul hS_mon)

#print axioms Andreev.Trace.Jump.monic_value_polynomial
#print axioms Andreev.Trace.Jump.storage_monic

end Andreev.Trace.Jump
