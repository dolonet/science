import MatrixRequest
import FamilyCost

namespace Andreev.Bit

open Andreev.Unroll DG285.Membership.FieldInput

theorem FamilyRequest.matrix {u : UniversalFamily} {I : Type*} (i : I → FamilyRequest u)
    (hr : ∀ j, 2 ≤ (i j).f.natDegree)
    (fit : ∀ j, (i j).f.natDegree * u.gates (i j).size ^ 2 ≤ (i j).p)
    (low : ∀ j, (i j).f.natDegree * u.gates (i j).size ^ 2 ≤ (i j).k + 1)
    (gap : ∀ j, 2 * u.gates (i j).size ^ 2 + 1 ≤ Q (i j).f - (i j).k) :
    ∃ t : ∀ j, (i j).setup.Table, FamilyRequest.Cost i t ∧
      ∀ j b v, ((t j).symbols b v).card = 1 := by
  obtain ⟨w, hw, one⟩ := FieldRequest.matrix (fun j => (i j).setup) hr fit low gap
  exact ⟨w, FamilyRequest.cost i hw, one⟩

#print axioms FamilyRequest.matrix

end Andreev.Bit
