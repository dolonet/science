import LagrangeValues

namespace Andreev.Trace

open Polynomial Finset
open scoped BigOperators

/-- Add the monic node polynomial to the Lagrange interpolant. -/
private theorem monic_interpolant {K T : Type} [Field K] [Fintype T] [Nonempty T]
    (x : T → K) (hx : Function.Injective x) (v : T → K) :
    ∃ S : K[X], S.Monic ∧ S.natDegree = Fintype.card T ∧
      (∀ t, S.eval (x t) = v t) ∧ (∀ a, S.eval a = monicValue x v a) := by
  classical
  let factor (t : T) : K[X] := X - Polynomial.C (x t)
  let N := ∏ t, factor t
  let P (t : T) := ∏ u in univ.erase t, factor u
  let term (t : T) := Polynomial.C (v t / (P t).eval (x t)) * P t
  let L := ∑ t, term t
  have factor_monic (t : T) : (factor t).Monic := monic_X_sub_C _
  have factor_deg (t : T) : (factor t).natDegree = 1 := natDegree_X_sub_C _
  have factor_eval (t u : T) : (factor t).eval (x u) = x u - x t := by
    simp [factor]
  have N_monic : N.Monic := monic_prod_of_monic _ _ fun t _ => factor_monic t
  have N_deg : N.natDegree = Fintype.card T := by
    rw [show N = ∏ t, factor t from rfl, natDegree_prod_of_monic _ _ (fun t _ => factor_monic t)]
    simp [factor_deg]
  have N_eval (t : T) : N.eval (x t) = 0 := by
    change (∏ t, factor t).eval (x t) = 0
    rw [eval_prod]
    exact prod_eq_zero (mem_univ t) (by rw [factor_eval, sub_self])
  have P_deg (t : T) : (P t).natDegree = Fintype.card T - 1 := by
    rw [show P t = ∏ u in univ.erase t, factor u from rfl,
      natDegree_prod_of_monic _ _ (fun u _ => factor_monic u)]
    simp [factor_deg, card_erase_of_mem (mem_univ t)]
  have P_eval_ne (t : T) : (P t).eval (x t) ≠ 0 := by
    change (∏ u in univ.erase t, factor u).eval (x t) ≠ 0
    rw [eval_prod]
    apply prod_ne_zero_iff.mpr
    intro u hu
    rw [factor_eval, sub_ne_zero]
    exact fun h => (mem_erase.mp hu).1 (hx h).symm
  have L_deg : L.natDegree < N.natDegree := by
    have hL : L.natDegree ≤ Fintype.card T - 1 := by
      apply natDegree_sum_le_of_forall_le
      intro t _
      exact (natDegree_C_mul_le _ _).trans (P_deg t).le
    rw [N_deg]
    exact hL.trans_lt (Nat.sub_lt Fintype.card_pos (by decide))
  have L_eval (t : T) : L.eval (x t) = v t := by
    change (∑ u, term u).eval (x t) = v t
    rw [eval_finset_sum, sum_eq_single t]
    · change (Polynomial.C (v t / (P t).eval (x t)) * P t).eval (x t) = v t
      rw [eval_mul, eval_C, div_mul_cancel₀ _ (P_eval_ne t)]
    · intro u _ hut
      have h : (P u).eval (x t) = 0 := by
        change (∏ w in univ.erase u, factor w).eval (x t) = 0
        rw [eval_prod]
        exact prod_eq_zero (mem_erase.mpr ⟨hut.symm, mem_univ t⟩)
          (by rw [factor_eval, sub_self])
      change (Polynomial.C (v u / (P u).eval (x u)) * P u).eval (x t) = 0
      rw [eval_mul, h, mul_zero]
    · exact fun h => (h (mem_univ t)).elim
  refine ⟨N + L, ?_, ?_, ?_, ?_⟩
  · exact (leadingCoeff_add_of_degree_lt' (degree_lt_degree L_deg)).trans N_monic
  · exact (natDegree_add_eq_left_of_natDegree_lt L_deg).trans N_deg
  · intro t
    rw [eval_add, N_eval, L_eval, zero_add]

  · intro a
    have hP (t : T) (b : K) : (P t).eval b = ∏ u in univ.erase t, (b - x u) := by
      change (∏ u in univ.erase t, factor u).eval b = _
      rw [eval_prod]
      simp [factor]
    change (N + ∑ t, term t).eval a = _
    rw [eval_add, eval_finset_sum, show N = ∏ t, factor t from rfl, eval_prod]
    simp [monicValue, factor, term, hP]

theorem exact_build_storage {K I T : Type} [Field K] [Fintype I] [Fintype T]
    [Nonempty I] [Nonempty T] (x : T → K) (hx : Function.Injective x)
    (Q W : I → K[X]) (hmon : ∀ i, (Q i).Monic) (hir : ∀ i, Irreducible (Q i))
    (hd : ∀ i, (Q i).natDegree = 3) (hin : Function.Injective Q)
    (hw : ∀ i, W i ≠ 0 ∧ (W i).natDegree < 3) (hn : ∀ i a, (Q i).eval a ≠ 0) :
    ∃ B M C, Storage Q B M C (Fintype.card T) ∧
      (∀ t, C.eval (x t) = M.eval (x t)) ∧ (∀ a, M.eval a ≠ 0) ∧
      (∀ i a, (B i).eval a / M.eval a = (W i).eval a / (Q i).eval a) ∧
      (∀ a, M.eval a = ∏ i, (Q i).eval a) ∧
      ∀ a, C.eval a = M.eval a *
        (monicValue x (fun t => 1 - ∑ i, (W i).eval (x t) / (Q i).eval (x t)) a +
          ∑ i, (W i).eval a / (Q i).eval a) := by
  classical
  let M := ∏ i, Q i
  let P (i : I) := ∏ j in univ.erase i, Q j
  let B (i : I) := W i * P i
  have M_factor (i : I) : M = Q i * P i :=
    (mul_prod_erase univ Q (mem_univ i)).symm
  have M_monic : M.Monic := monic_prod_of_monic _ _ fun i _ => hmon i
  have M_deg : M.natDegree = 3 * Fintype.card I := by
    change (∏ i, Q i).natDegree = _
    rw [natDegree_prod_of_monic _ _ (fun i _ => hmon i)]
    simp [hd, Nat.mul_comm]
  have P_monic (i : I) : (P i).Monic :=
    monic_prod_of_monic _ _ fun j _ => hmon j
  have B_deg (i : I) : (B i).natDegree < M.natDegree := by
    have hW : (W i).natDegree < (Q i).natDegree := by
      rw [hd]
      exact (hw i).2
    calc
      (B i).natDegree = (W i).natDegree + (P i).natDegree :=
        natDegree_mul (hw i).1 (P_monic i).ne_zero
      _ < (Q i).natDegree + (P i).natDegree := Nat.add_lt_add_right hW _
      _ = M.natDegree := by rw [M_factor i, (hmon i).natDegree_mul (P_monic i)]
  have B_other (i j : I) (hij : i ≠ j) : Q i ∣ B j :=
    dvd_mul_of_dvd_right (dvd_prod_of_mem Q (mem_erase.mpr ⟨hij, mem_univ i⟩)) (W j)
  have B_not_dvd (i : I) : ¬ Q i ∣ B i := by
    have hp : Prime (Q i) := (hir i).prime
    have hW : ¬ Q i ∣ W i := by
      intro h
      have hle := natDegree_le_of_dvd h (hw i).1
      rw [hd] at hle
      exact (not_le_of_gt (hw i).2) hle
    have hP : ¬ Q i ∣ P i := by
      apply hp.not_dvd_finset_prod
      intro j hj h
      have hQ : Q i = Q j :=
        eq_of_monic_of_associated (hmon i) (hmon j) ((hir i).associated_of_dvd (hir j) h)
      exact (mem_erase.mp hj).1 (hin hQ).symm
    intro h
    exact (hp.dvd_mul.mp h).elim hW hP
  have P_eval_ne (i : I) (a : K) : (P i).eval a ≠ 0 := by
    change (∏ j in univ.erase i, Q j).eval a ≠ 0
    rw [eval_prod]
    exact prod_ne_zero_iff.mpr fun j _ => hn j a
  have M_eval (a : K) : M.eval a = ∏ i, (Q i).eval a := by
    change (∏ i, Q i).eval a = _
    rw [eval_prod]
  have M_eval_ne (a : K) : M.eval a ≠ 0 := by
    rw [M_eval]
    exact prod_ne_zero_iff.mpr fun i _ => hn i a
  let value (i : I) (a : K) := (W i).eval a / (Q i).eval a
  have B_ratio (i : I) (a : K) : (B i).eval a / M.eval a = value i a := by
    change (W i * P i).eval a / M.eval a = _
    rw [M_factor i, eval_mul, eval_mul]
    exact mul_div_mul_right _ _ (P_eval_ne i a)
  obtain ⟨S, hS_monic, hS_deg, hS_eval, hS_value⟩ :=
    monic_interpolant x hx (fun t => 1 - ∑ i, value i (x t))
  let C := M * S + ∑ i, B i
  have MS_deg : (M * S).natDegree = 3 * Fintype.card I + Fintype.card T := by
    rw [M_monic.natDegree_mul hS_monic, M_deg, hS_deg]
  have sum_B_deg : (∑ i, B i).natDegree < (M * S).natDegree := by
    have h : (∑ i, B i).natDegree ≤ M.natDegree := by
      exact natDegree_sum_le_of_forall_le _ _ fun i _ => (B_deg i).le
    rw [MS_deg]
    exact h.trans_lt (by rw [M_deg]; exact Nat.lt_add_of_pos_right Fintype.card_pos)
  have residue (i : I) : Q i ∣ C - B i := by
    change Q i ∣ M * S + (∑ j, B j) - B i
    rw [← sum_erase_add univ B (mem_univ i), ← add_assoc, add_sub_cancel_right]
    refine dvd_add (dvd_mul_of_dvd_left ⟨P i, M_factor i⟩ S) (dvd_sum ?_)
    exact fun j hj => B_other i j (mem_erase.mp hj).1.symm
  have not_dvd_C (i : I) : ¬ Q i ∣ C := by
    intro h
    apply B_not_dvd i
    simpa using dvd_sub h (residue i)
  have C_eval (a : K) : C.eval a = M.eval a * (S.eval a + ∑ i, value i a) := by
    have B_eval (i : I) : (B i).eval a = M.eval a * value i a := by
      rw [mul_comm]
      exact (div_eq_iff (M_eval_ne a)).mp (B_ratio i a)
    change (M * S + ∑ i, B i).eval a = _
    rw [eval_add, eval_mul, eval_finset_sum]
    simp_rw [B_eval]
    rw [← mul_sum, ← mul_add]
  refine ⟨B, M, C, ⟨hmon, hir, hin, rfl, M_deg, M_monic.ne_zero,
    (natDegree_add_eq_left_of_natDegree_lt sum_B_deg).trans MS_deg,
    residue, not_dvd_C, B_deg, B_other⟩, ?_, M_eval_ne, B_ratio, M_eval, ?_⟩
  · intro t
    rw [C_eval, hS_eval, sub_add_cancel, mul_one]
  · intro a
    rw [C_eval, hS_value]

theorem build_storage {K I T : Type} [Field K] [Fintype I] [Fintype T]
    [Nonempty I] [Nonempty T] (x : T → K) (hx : Function.Injective x)
    (Q W : I → K[X]) (hmon : ∀ i, (Q i).Monic) (hir : ∀ i, Irreducible (Q i))
    (hd : ∀ i, (Q i).natDegree = 3) (hQ_inj : Function.Injective Q)
    (hw : ∀ i, W i ≠ 0 ∧ (W i).natDegree < 3) (_hn : ∀ i t, (Q i).eval (x t) ≠ 0) :
    ∃ B M C, Storage Q B M C (Fintype.card T) ∧
      (∀ t, C.eval (x t) = M.eval (x t)) ∧ (∀ t, M.eval (x t) ≠ 0) ∧
      ∀ i t, (B i).eval (x t) / M.eval (x t) = (W i).eval (x t) / (Q i).eval (x t) := by
  have hQ_eval_ne (i : I) (a : K) : (Q i).eval a ≠ 0 := by
    intro h
    have hdiv := (dvd_iff_isRoot).mpr h
    have heq : X - Polynomial.C a = Q i :=
      eq_of_monic_of_associated (monic_X_sub_C a) (hmon i)
        ((irreducible_X_sub_C a).associated_of_dvd (hir i) hdiv)
    have hdeg := congrArg natDegree heq
    rw [natDegree_X_sub_C, hd] at hdeg
    contradiction
  obtain ⟨B, M, C, hstorage, hC, hM, hB, _, _⟩ :=
    exact_build_storage x hx Q W hmon hir hd hQ_inj hw hQ_eval_ne
  exact ⟨B, M, C, hstorage, hC, fun t => hM (x t), fun i t => hB i (x t)⟩

#print axioms exact_build_storage
#print axioms build_storage

end Andreev.Trace
