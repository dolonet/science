import Plane

open Polynomial
open scoped BigOperators Classical

namespace DG29.TraceKernel

variable {K : Type*} [Field K]

/-- The locator polynomial for a finite set of addresses. -/
noncomputable def locator (T : Finset K) : K[X] :=
  ∏ t ∈ T, (X - C t)

theorem locator_monic (T : Finset K) : (locator T).Monic :=
  monic_prod_of_monic _ _ fun t _ => monic_X_sub_C t

theorem locator_degree (T : Finset K) : (locator T).natDegree = T.card := by
  unfold locator
  rw [natDegree_prod _ _ (fun t _ => X_sub_C_ne_zero t)]
  simp

theorem locator_eval_zero (T : Finset K) (v : K) :
    (locator T).eval v = 0 ↔ v ∈ T := by
  classical
  simp only [locator, eval_prod, eval_sub, eval_X, eval_C, Finset.prod_eq_zero_iff, sub_eq_zero]
  simp [eq_comm]

theorem locator_insert_factor (T : Finset K) {v : K} (hv : v ∈ T) :
    locator T = (X - C v) * locator (T.erase v) := by
  classical
  unfold locator
  exact (Finset.mul_prod_erase T (fun t => X - C t) hv).symm

theorem locator_dvd (T : Finset K) (U : K[X])
    (hU : ∀ t ∈ T, U.eval t = 0) : locator T ∣ U := by
  classical
  by_cases h : U = 0
  · simp [h]
  change (T.val.map fun t => X - C t).prod ∣ U
  rw [Multiset.prod_X_sub_C_dvd_iff_le_roots h]
  apply (Multiset.le_iff_subset T.nodup).mpr
  intro t ht
  exact (mem_roots h).mpr (hU t ht)

private noncomputable def interpBasis (T : Finset K) (t : K) : K[X] := by
  classical
  exact C ((locator (T.erase t)).eval t)⁻¹ * locator (T.erase t)

private theorem interpBasis_eval (T : Finset K) {t v : K}
    (hv : v ∈ T) : (interpBasis T t).eval v = if t = v then 1 else 0 := by
  classical
  rw [interpBasis, eval_mul, eval_C]
  by_cases he : t = v
  · subst v
    rw [if_pos rfl, inv_mul_cancel]
    simp [locator_eval_zero]
  · have hm : v ∈ T.erase t := Finset.mem_erase.mpr ⟨Ne.symm he, hv⟩
    rw [if_neg he, (locator_eval_zero _ _).mpr hm, mul_zero]

/-- Lagrange interpolation on a nonempty finite set. -/
theorem interpolate (T : Finset K) (hT : 0 < T.card) (a : K → K) :
    ∃ V : K[X], V.natDegree < T.card ∧ ∀ t ∈ T, V.eval t = a t := by
  classical
  refine ⟨∑ t ∈ T, C (a t) * interpBasis T t, ?_, ?_⟩
  · refine lt_of_le_of_lt ?_ (Nat.sub_lt hT Nat.zero_lt_one)
    apply natDegree_sum_le_of_forall_le
    intro t ht
    unfold interpBasis
    refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
    rw [locator_degree, Finset.card_erase_of_mem ht]
  · intro t ht
    simp only [eval_finset_sum, eval_mul, eval_C, interpBasis_eval T ht, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_eq_single t]
    · simp
    · intro i _ hi
      simp [hi]
    · simp [ht]

theorem interpolation_unique (T : Finset K) {U V : K[X]}
    (hU : U.natDegree < T.card) (hV : V.natDegree < T.card)
    (hev : ∀ t ∈ T, U.eval t = V.eval t) : U = V := by
  classical
  by_contra hne
  have hn : U - V ≠ 0 := sub_ne_zero.mpr hne
  have hd : T.card ≤ (U - V).natDegree := by
    apply card_le_degree_of_subset_roots
    intro t ht
    exact (mem_roots hn).mpr (by simp [IsRoot, hev t ht])
  exact (not_le_of_gt (lt_of_le_of_lt (natDegree_sub_le _ _) (max_lt hU hV))) hd

/-- A proper fraction with denominator `locator T` is a sum of simple fractions. -/
theorem partialFractions (T : Finset K) {B : K[X]} (hB : B.natDegree < T.card) :
    ∃ b : K → K, ∀ v ∉ T, B.eval v / (locator T).eval v =
      ∑ t ∈ T, b t / (v - t) := by
  classical
  let b := fun t => B.eval t / (locator (T.erase t)).eval t
  refine ⟨b, ?_⟩
  have hrepr : B = ∑ t ∈ T, C (B.eval t) * interpBasis T t := by
    apply interpolation_unique T hB
    · refine lt_of_le_of_lt ?_ (Nat.sub_lt (Nat.zero_le _ |>.trans_lt hB) Nat.zero_lt_one)
      apply natDegree_sum_le_of_forall_le
      intro t ht
      unfold interpBasis
      refine (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans ?_)
      rw [locator_degree, Finset.card_erase_of_mem ht]
    · intro t ht
      simp only [eval_finset_sum, eval_mul, eval_C, interpBasis_eval T ht, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single t]
      · simp
      · intro i _ hi
        simp [hi]
      · simp [ht]
  intro v hv
  conv_lhs => rw [hrepr]
  simp only [eval_finset_sum, eval_mul, eval_C, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro t ht
  have hvt : v - t ≠ 0 := sub_ne_zero.mpr (fun he => hv (he.symm ▸ ht))
  have herase : (locator (T.erase t)).eval v ≠ 0 := by
    exact (locator_eval_zero _ _).not.mpr (fun he => hv (Finset.mem_of_mem_erase he))
  rw [interpBasis, eval_mul, eval_C]
  have hfactor := congrArg (Polynomial.eval v) (locator_insert_factor T ht)
  simp only [eval_mul, eval_sub, eval_X, eval_C] at hfactor
  rw [hfactor]
  dsimp only [b]
  have htEval : (locator (T.erase t)).eval t ≠ 0 := by
    simp [locator_eval_zero]
  field_simp [hvt, herase, htEval]
  ring

end DG29.TraceKernel
