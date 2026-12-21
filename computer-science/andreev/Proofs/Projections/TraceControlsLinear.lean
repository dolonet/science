import Mathlib.LinearAlgebra.Dual
import Mathlib.LinearAlgebra.Dimension.RankNullity

open scoped BigOperators Classical
open Function Module Submodule FiniteDimensional

namespace DG29.TraceControls

variable {k V ι β : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A spanning indexed family contains a basis indexed by a subset of its original indices. -/
theorem subfamilyBasis (v : ι → V) (hv : span k (Set.range v) = ⊤) :
    ∃ (I : Set ι) (B : Basis I k V), ∀ i, B i = v i := by
  obtain ⟨I, hI, hmax⟩ := exists_maximal_independent k v
  have he : Set.range (fun i : I => v i) = v '' I := by
    ext x
    simp
  have hs : span k (Set.range v) ≤ span k (Set.range (fun i : I => v i)) := by
    rw [span_le, he]
    rintro _ ⟨i, rfl⟩
    by_cases hi : i ∈ I
    · exact subset_span ⟨i, hi, rfl⟩
    · obtain ⟨a, ha, hamem⟩ := hmax i hi
      have hh := Submodule.smul_mem (span k (v '' I)) a⁻¹ hamem
      rwa [smul_smul, inv_mul_cancel ha, one_smul] at hh
  rw [hv] at hs
  exact ⟨I, Basis.mk hI hs, fun i => Basis.mk_apply _ _ i⟩

/-- Zero extension from a subset of coordinate positions. -/
noncomputable def zeroExtend (I : Set ι) : (I → k) →ₗ[k] (ι → k) where
  toFun u i := if h : i ∈ I then u ⟨i, h⟩ else 0
  map_add' u v := by
    funext i
    by_cases h : i ∈ I <;> simp [h]
  map_smul' a u := by
    funext i
    by_cases h : i ∈ I <;> simp [h]

theorem zeroExtend_on {I : Set ι} (u : I → k) (i : I) :
    zeroExtend I u i = u i := dif_pos i.property

theorem zeroExtend_off {I : Set ι} (u : I → k) {i : ι} (hi : i ∉ I) :
    zeroExtend I u i = 0 := dif_neg hi

private theorem zeroExtend_basis {I : Set ι} [Fintype I] [Fintype ι] (i : I) :
    zeroExtend I (Pi.basisFun k I i) = Pi.basisFun k ι i.val := by
  ext j
  by_cases hj : j ∈ I
  · rw [show zeroExtend I (Pi.basisFun k I i) j = Pi.basisFun k I i ⟨j, hj⟩ from dif_pos hj]
    simp [Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff]
  · rw [zeroExtend_off _ hj]
    have hne : (i : ι) ≠ j := fun h => hj (h ▸ i.property)
    simp [Pi.basisFun_apply, Pi.single_apply, hne, Ne.symm hne]

private theorem checks_span [FiniteDimensional k V] (E : ι → V →ₗ[k] k)
    (hE : ∀ w, (∀ i, E i w = 0) → w = 0) :
    span k (Set.range E) = ⊤ := by
  let L : Subspace k (Module.Dual k V) := span k (Set.range E)
  have hc : L.dualCoannihilator = ⊥ := by
    apply eq_bot_iff.mpr
    intro w hw
    rw [Submodule.mem_bot]
    apply hE w
    intro i
    exact (Submodule.mem_dualCoannihilator w).mp hw (E i) (subset_span (Set.mem_range_self i))
  have h := Subspace.dualCoannihilator_dualAnnihilator_eq (W := L)
  rw [hc, Submodule.dualAnnihilator_bot] at h
  exact h.symm

/-- Select independent evaluations and then a subset giving invertible readout. -/
theorem selectControls [FiniteDimensional k V] [Fintype ι] [Fintype β]
    (E : ι → V →ₗ[k] k) (hE : ∀ w, (∀ i, E i w = 0) → w = 0)
    (P : V →ₗ[k] (β → k)) (hP : Surjective P) :
    ∃ (I : Set ι) (S : Set I) (e : V ≃ₗ[k] (I → k)) (Φ : (S → k) ≃ₗ[k] (β → k)),
      Nat.card I = finrank k V ∧ Nat.card S = Fintype.card β ∧
      (∀ w i, e w i = E i w) ∧
      ∀ u, P (e.symm (zeroExtend S u)) = Φ u := by
  classical
  obtain ⟨I, B, hB⟩ := subfamilyBasis E (checks_span E hE)
  let e : V ≃ₗ[k] (I → k) := (Module.evalEquiv k V).trans B.dualBasis.equivFun
  have he (w : V) (i : I) : e w i = E i w := by
    change B.dualBasis.equivFun (Module.evalEquiv k V w) i = E i w
    rw [Basis.equivFun_apply, B.dualBasis_repr, hB i]
    rfl
  let Γ : (I → k) →ₗ[k] (β → k) := P.comp e.symm.toLinearMap
  have hΓ : Surjective Γ := hP.comp e.symm.surjective
  let col := fun i : I => Γ (Pi.basisFun k I i)
  have hc : span k (Set.range col) = ⊤ := by
    dsimp only [col]
    change span k (Set.range (Γ ∘ Pi.basisFun k I)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hΓ]
  obtain ⟨S, C, hC⟩ := subfamilyBasis col hc
  refine ⟨I, S, e, C.equivFun.symm, ?_, ?_, he, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Subspace.dual_finrank_eq]
    exact (finrank_eq_card_basis B).symm
  · rw [Nat.card_eq_fintype_card, ← finrank_eq_card_basis C, finrank_pi]
  · have hmaps : Γ.comp (zeroExtend S) = C.equivFun.symm.toLinearMap := by
      apply (Pi.basisFun k S).ext
      intro i
      rw [LinearMap.comp_apply, zeroExtend_basis, LinearEquiv.coe_coe,
        Basis.equivFun_symm_apply, ← show C i = Γ (Pi.basisFun k I i.val) from hC i]
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        simp [Pi.basisFun_apply, Pi.single_apply, hj, Ne.symm hj]
      · simp
    intro u
    exact LinearMap.congr_fun hmaps u

/-- The selected checks uniquely determine a correction in every affine fiber. -/
theorem affineControls {Q α : Type*} [AddCommGroup Q] [Module k Q]
    [FiniteDimensional k V] [Fintype ι] [Fintype β]
    (constraints : V →ₗ[k] Q) (checks : ι → V →ₗ[k] k) (readout : V →ₗ[k] (β → k))
    (base : α → V) (hbase : ∀ a i, checks i (base a) = 0)
    (hsep : ∀ w : ↥(LinearMap.ker constraints), (∀ i, checks i w.val = 0) → w = 0)
    (hreadout : Surjective (readout.comp constraints.ker.subtype)) :
    ∃ (I : Set ι) (S : Set I) (Φ : (S → k) ≃ₗ[k] (β → k)),
      Nat.card I = finrank k ↥(LinearMap.ker constraints) ∧ Nat.card S = Fintype.card β ∧
      (∀ a u, ∃! v, constraints v = constraints (base a) ∧
        ∀ i : I, checks i v = zeroExtend S u i) ∧
      ∀ a u v, constraints v = constraints (base a) →
        (∀ i : I, checks i v = zeroExtend S u i) → readout v = readout (base a) + Φ u := by
  obtain ⟨I, S, e, Φ, hdim, hsize, he, hΦ⟩ :=
    selectControls (fun i => (checks i).comp constraints.ker.subtype) hsep
      (readout.comp constraints.ker.subtype) hreadout
  have hw (a : α) (u : S → k) (v : V) (hv : constraints v = constraints (base a))
      (hcheck : ∀ i : I, checks i v = zeroExtend S u i) :
      v = base a + (e.symm (zeroExtend S u)).val := by
    let w : ↥(LinearMap.ker constraints) := ⟨v - base a, by simp only [LinearMap.mem_ker, map_sub, hv, sub_self]⟩
    have hwe : e w = zeroExtend S u := by
      funext i
      rw [he]
      change checks i (v - base a) = _
      rw [map_sub, hbase, sub_zero, hcheck]
    have h := congrArg Subtype.val (e.symm_apply_eq.mpr hwe.symm)
    change (e.symm (zeroExtend S u)).val = v - base a at h
    rw [h, add_comm, sub_add_cancel]
  refine ⟨I, S, Φ, hdim, hsize, ?_, ?_⟩
  · intro a u
    let w := e.symm (zeroExtend S u)
    refine ⟨base a + w.val, ⟨?_, ?_⟩, ?_⟩
    · rw [map_add, LinearMap.mem_ker.mp w.property, add_zero]
    · intro i
      rw [map_add, hbase, zero_add]
      exact (he w i).symm.trans (congrFun (e.apply_symm_apply _) i)
    · intro v hv
      exact hw a u v hv.1 hv.2
  · intro a u v hv hc
    rw [hw a u v hv hc, map_add]
    exact congrArg (readout (base a) + ·) (hΦ u)

#print axioms selectControls
#print axioms affineControls

end DG29.TraceControls
