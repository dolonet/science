import OrderedDual
import OrderedShift

namespace Andreev.Two

open DG29.TraceControls

variable {k V Q ι β : Type} [Field k] [AddCommGroup V] [Module k V]
    [AddCommGroup Q] [Module k Q]

/-- The affine-fiber argument of TraceControlsLinear, with both chosen
coordinate maps supplied so that their computation can be tracked. -/
theorem fixedFiber
    (constraints : V →ₗ[k] Q) (checks : ι → V →ₗ[k] k) (readout : V →ₗ[k] (β → k))
    {I : Set ι} {S : Set I}
    (e : ↥(LinearMap.ker constraints) ≃ₗ[k] (I → k)) (Φ : (S → k) ≃ₗ[k] (β → k))
    (he : ∀ w i, e w i = checks i.val w.val)
    (hΦ : ∀ u, readout (e.symm (zeroExtend S u)).val = Φ u)
    (base : V) (hbase : ∀ i, checks i base = 0)
    (u : S → k) :
    (∃! v, constraints v = constraints base ∧ ∀ i : I, checks i v = zeroExtend S u i) ∧
    ∀ v, constraints v = constraints base →
      (∀ i : I, checks i v = zeroExtend S u i) → readout v = readout base + Φ u := by
  let w := e.symm (zeroExtend S u)
  have hw (v : V) (hv : constraints v = constraints base)
      (hcheck : ∀ i : I, checks i v = zeroExtend S u i) :
      v = base + w.val := by
    let d : ↥(LinearMap.ker constraints) := ⟨v - base, by simp only [LinearMap.mem_ker, map_sub, hv, sub_self]⟩
    have hde : e d = zeroExtend S u := by
      funext i
      rw [he]
      change checks i (v - base) = _
      rw [map_sub, hbase, sub_zero, hcheck]
    have h : w.val = v - base := congrArg Subtype.val (e.symm_apply_eq.mpr hde.symm)
    rw [h, add_comm, sub_add_cancel]
  constructor
  · refine ⟨base + w.val, ⟨?_, ?_⟩, fun v hv => hw v hv.1 hv.2⟩
    · rw [map_add, LinearMap.mem_ker.mp w.property, add_zero]
    · intro i
      rw [map_add, hbase, zero_add]
      exact (he w i).symm.trans (congrFun (e.apply_symm_apply _) i)
  · intro v hv hc
    rw [hw v hv hc, map_add]
    exact congrArg (readout base + ·) (hΦ u)

#print axioms fixedFiber

end Andreev.Two
