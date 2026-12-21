import OddRequest
import FixedSingle

namespace Andreev.Bit

open DG285.Membership.FieldInput

theorem FieldRequest.trace {I : Type*} (i : I → FieldRequest)
    (hh : ∀ j, 2 ≤ (i j).f.natDegree)
    (bound : ∀ j, (48504000000 : ℝ) * (i j).s * Real.logb 2 (Q (i j).f) ≤
      fixedMargin (i j).p (i j).f.natDegree (i j).k) :
    ∃ t : ∀ j, (i j).Table, SingleTime (fun j => (i j).word) (fun j => (i j).number) t := by
  let a (j : I) := WideInput.ofCircuit (i j).f (i j).monic (i j).s (i j).k
    (i j).c (i j).hs (i j).hm (i j).below
    ((bound j).trans (fixed_room (i j).hp.out.two_le))
  obtain ⟨t, timed, _⟩ := fixed_single a (fun _ => rfl) hh bound
  exact ⟨t, ⟨⟨TestTime.ofBools (e := fun j => (i j).number.prod (i j).number)
    (a := fun j e => (t j).matrix e.1 e.2) timed.cells, timed.addresses, timed.lists⟩,
    timed.forward⟩⟩

end Andreev.Bit

#print axioms Andreev.Bit.FieldRequest.trace
