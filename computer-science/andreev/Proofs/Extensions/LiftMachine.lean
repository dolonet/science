import LiftDecide
import FamilyCost

namespace Andreev.Bit

open Andreev.Network Andreev.Nonprime

theorem FieldRequest.nonprime_cost {I : Type*} (i : I → FieldRequest) {t : I → ℝ}
    (b : ∀ j, Budget (i j).p (i j).f.natDegree (i j).s (i j).k (t j)) :
    ∃ w : ∀ j, (i j).Table, SingleCost (fun j => (i j).word) (fun j => (i j).number) w := by
  obtain ⟨w, hw⟩ := FieldRequest.nonprime i b
  exact ⟨w, FieldRequest.cost i hw⟩

theorem FamilyRequest.nonprime_cost {u : UniversalFamily} {I : Type*}
    (i : I → FamilyRequest u) {t : I → ℝ}
    (b : ∀ j, Budget (i j).p (i j).f.natDegree (u.gates (i j).size) (i j).k (t j)) :
    ∃ w : ∀ j, (i j).setup.Table, FamilyRequest.Cost i w := by
  obtain ⟨w, hw⟩ := FieldRequest.nonprime (fun j => (i j).setup) b
  exact ⟨w, FamilyRequest.cost i hw⟩

end Andreev.Bit

#print axioms Andreev.Bit.FieldRequest.nonprime_cost
#print axioms Andreev.Bit.FamilyRequest.nonprime_cost
