import TraceControlsLinear
import PrefixBasis

namespace Andreev.Two

open Andreev.Bit DG29.TraceControls

private theorem zeroExtend_basis {K ι : Type} [Field K] [Fintype ι]
    (S : Set ι) [Fintype S] (i : S) :
    zeroExtend S (Pi.basisFun K S i) = Pi.basisFun K ι i.val := by
  classical
  ext j
  by_cases hj : j ∈ S
  · rw [show zeroExtend S (Pi.basisFun K S i) j =
          Pi.basisFun K S i ⟨j, hj⟩ from zeroExtend_on _ ⟨j, hj⟩]
    simp [Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff]
  · rw [zeroExtend_off _ hj]
    have hne : (i : ι) ≠ j := fun h => hj (h ▸ i.property)
    simp [Pi.basisFun_apply, Pi.single_apply, hne, Ne.symm hne]

/-- The leading columns give invertible readout on the selected coordinates. -/
theorem orderedShift {K ι B : Type} [Field K] [Fintype ι] [Fintype B]
    (f : Numbering ι) (P : (ι → K) →ₗ[K] (B → K)) (hP : Function.Surjective P) :
    let S : Set ι := {i | leadingCol f (fun a => P (Pi.basisFun K ι a)) i}
    ∃ Φ : (S → K) ≃ₗ[K] (B → K), Nat.card S = Fintype.card B ∧
      ∀ u, P (zeroExtend S u) = Φ u := by
  classical
  let col := fun i : ι => P (Pi.basisFun K ι i)
  let S : Set ι := {i | leadingCol f col i}
  change ∃ Φ : (S → K) ≃ₗ[K] (B → K), Nat.card S = Fintype.card B ∧
    ∀ u, P (zeroExtend S u) = Φ u
  letI : Fintype S := Fintype.ofFinite S
  have hspan : Submodule.span K (Set.range col) = ⊤ := by
    change Submodule.span K (Set.range (P ∘ Pi.basisFun K ι)) = ⊤
    rw [Set.range_comp, ← Submodule.map_span, Basis.span_eq, Submodule.map_top,
      LinearMap.range_eq_top.mpr hP]
  have hLI : LinearIndependent K (fun i : S => col i.val) :=
    leadingCol_linearIndependent f col
  have hTop : ⊤ ≤ Submodule.span K (Set.range (fun i : S => col i.val)) := by
    exact ((leadingCol_span f col).trans hspan).ge
  let C := Basis.mk hLI hTop
  have hC (i : S) : C i = col i.val := Basis.mk_apply _ _ i
  -- Adapt the readout step of TraceControls.selectControls to the leading-column basis.
  refine ⟨C.equivFun.symm, ?_, ?_⟩
  · rw [← finrank_eq_nat_card_basis C, FiniteDimensional.finrank_pi]
  · have hmaps : P.comp (zeroExtend S) = C.equivFun.symm.toLinearMap := by
      apply (Pi.basisFun K S).ext
      intro i
      rw [LinearMap.comp_apply, zeroExtend_basis, LinearEquiv.coe_coe]
      change col i.val = _
      rw [← hC i]
      apply C.equivFun.injective
      rw [C.equivFun.apply_symm_apply]
      funext j
      rw [Basis.equivFun_self, Pi.basisFun_apply, LinearMap.stdBasis_apply']
    intro u
    exact LinearMap.congr_fun hmaps u

#print axioms Andreev.Two.orderedShift

end Andreev.Two
