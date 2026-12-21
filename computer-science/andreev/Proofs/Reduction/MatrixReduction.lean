import CompleteClasses
import BinaryOutput
import PrepareInput

namespace Andreev.Bit

open Andreev.Unroll DG285.Plane DG285.Membership.FieldInput

variable {w : Construction}

theorem plain_reduction (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
  {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
  (B : ℕ) (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3)
    (cells : WordTime BuildInput.word
    (fun i => List.ofFn (entries (index i.f i.monic) (w i)))) :
    WitnessReduction (matrixWitness u false k) := by
  intro p R hr
  obtain ⟨m,c,time,ok⟩ := verifier_circuits p hr.1
  let f (x : List Bool) := prep u hu k B hk (c x)
  obtain ⟨out,hout,exactly⟩ := plain_output (w := w) cells f
    (prep_time u hu cap B hk c time) (fun x => prep_atOrder u hu k B hk (c x))
  refine ⟨out,hout,?_⟩
  intro x
  obtain ⟨e⟩ := exactly x
  exact ⟨(Equiv.subtypeEquivRight (fun b => (ok x b).symm)).trans e⟩

theorem nonzero_reduction (u : FieldScope) (hu : ∀ p, u = .powers p → p.Prime)
  {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
  (B : ℕ) (hk : ∀ q ≥ B, johnson q ≤ k q ∧ k q ≤ q / 3)
    (h : BuildTime w) :
    WitnessReduction (matrixWitness u true k) := by
  intro p R hr
  obtain ⟨m,c,time,ok⟩ := flagged_circuits hr
  let f (x : List Bool) := prep u hu k B hk (c x)
  obtain ⟨out,hout,exactly⟩ := h.nonzero_output f
    (prep_time u hu cap B hk c time) (fun x => prep_atOrder u hu k B hk (c x))
    (fun x => (ok x).1)
  refine ⟨out,hout,?_⟩
  intro x
  obtain ⟨e⟩ := exactly x
  exact ⟨(flagEquiv (ok x).2).symm.trans e⟩

#print axioms plain_reduction
#print axioms nonzero_reduction

end Andreev.Bit
