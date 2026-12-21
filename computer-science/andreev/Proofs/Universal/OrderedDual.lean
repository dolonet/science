import TraceControlsLinear
import PrefixBasis

namespace Andreev.Two

open Andreev.Bit Module Submodule FiniteDimensional

variable {K V C ι : Type} [Field K] [AddCommGroup V] [Module K V]

-- The annihilator argument from DG29.TraceControls.checks_span.
private theorem orderedChecksSpan [FiniteDimensional K V] (E : ι → V →ₗ[K] K)
    (hE : ∀ w, (∀ i, E i w = 0) → w = 0) :
    span K (Set.range E) = ⊤ := by
  let L : Subspace K (Module.Dual K V) := span K (Set.range E)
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

/-- The leading check columns on a spanning family give dual coordinates on the space. -/
theorem orderedDual [FiniteDimensional K V] [Fintype ι] [Fintype C]
    (f : Numbering ι) (E : ι → V →ₗ[K] K) (hE : ∀ w, (∀ i, E i w = 0) → w = 0)
    (v : C → V) (hv : span K (Set.range v) = ⊤) :
    let I : Set ι := {i | leadingCol f (fun a c => E a (v c)) i}
    ∃ e : V ≃ₗ[K] (I → K), Nat.card I = finrank K V ∧ ∀ w i, e w i = E i w := by
  classical
  let I : Set ι := {i | leadingCol f (fun a c => E a (v c)) i}
  change ∃ e : V ≃ₗ[K] (I → K), Nat.card I = finrank K V ∧ ∀ w i, e w i = E i w
  let T : Module.Dual K V →ₗ[K] (C → K) :=
    LinearMap.pi fun c => LinearMap.applyₗ (R := K) (v c)
  have hT : Function.Injective T := by
    intro g h hgh
    exact LinearMap.ext_on_range hv (fun c => congrFun hgh c)
  let checks : I → Module.Dual K V := fun i => E i
  have hi : LinearIndependent K checks :=
    LinearIndependent.of_comp T (leadingCol_linearIndependent f (fun a c => E a (v c)))
  have hs : span K (Set.range checks) = span K (Set.range E) := by
    apply LinearMap.map_injective (LinearMap.ker_eq_bot.mpr hT)
    simpa only [Submodule.map_span, ← Set.range_comp] using
      leadingCol_span f (fun a c => E a (v c))
  let B : Basis I K (Module.Dual K V) := Basis.mk hi ((hs.trans (orderedChecksSpan E hE)).ge)
  let e : V ≃ₗ[K] (I → K) := (Module.evalEquiv K V).trans B.dualBasis.equivFun
  refine ⟨e, ?_, ?_⟩
  · rw [Nat.card_eq_fintype_card, ← Subspace.dual_finrank_eq]
    exact (finrank_eq_card_basis B).symm
  · intro w i
    change B.dualBasis.equivFun (Module.evalEquiv K V w) i = E i w
    rw [Basis.equivFun_apply, B.dualBasis_repr, show B i = E i from Basis.mk_apply _ _ i]
    rfl

end Andreev.Two

#print axioms Andreev.Two.orderedDual
