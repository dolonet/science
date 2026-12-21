import FamilyRequest
import PrefixCost
import OddRequest
import SingleCatalogue

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

variable {u : UniversalFamily} {I : Type*}
  (i : I → FamilyRequest u) {t : ∀ j, (i j).setup.Table}

abbrev FamilyRequest.Programs (i : I → FamilyRequest u) :=
  (j : I) × (Fin (programCount (i j).size) → Bool)

structure FamilyRequest.Cost (i : I → FamilyRequest u) (t : ∀ j, (i j).setup.Table) : Prop where
  build : SingleCost (fun j => (i j).word) (fun j => (i j).setup.number) t
  settings : SingleCost
    (fun a : FamilyRequest.Programs i => wordPair (i a.1).word (List.ofFn a.2))
    (fun a => (i a.1).setup.number) (fun a => (t a.1).programmed a.2)
  program : OrderTime (fun j => j.size.val) ToProgram.word (fun j => List.ofFn j.bits)

theorem FamilyRequest.cost
    (h : SingleTime (fun j => (i j).setup.word) (fun j => (i j).setup.number) t) :
    FamilyRequest.Cost i t := by
  let s := fun j => (i j).size
  have setup := (FamilyRequest.setup_time u).reindex i
  have env := WordTime.self (fun j => (i j).word)
  have size : WordTime (fun j => (i j).word) (fun j => sizeWord (s j)) := env.left
  have program := size.trans (programCount_time.reindex s)
  have data := h.pull id setup
  have field := FieldRequest.field_time.pull (fun j => (i j).setup) setup
  have both := SingleTime.prefixCost (r := fun j => programCount (s j))
    (n := fun j => (s j).val) (acc := fun j => (u.circuit (s j)).accepted)
    data field program size env.right.right.right (fun j => (i j).setup.inputs_le)
    (fun j => (i j).below) (c := 21) (fun j => (i j).length)
  exact ⟨both.1,both.2,ToProgram.order⟩

theorem FamilyRequest.odd {a : I → ℕ}
    (mode : ∀ j, a j = 1 ∨ a j = 2)
    (card : ∀ j, Q (i j).f = (i j).p ^ (a j * 2))
    (room : ∀ j, 2^67 * u.gates (i j).size ≤ (i j).p ^ a j)
    (low : ∀ j, 1600000 * u.gates (i j).size ≤ (i j).k)
    (gap : ∀ j, 1600000 * u.gates (i j).size ≤ Q (i j).f - (i j).k) :
    ∃ t : ∀ j, (i j).setup.Table, FamilyRequest.Cost i t ∧
      ∀ j b v, ((t j).symbols b v).card = 1 := by
  obtain ⟨w, hw, one⟩ := FieldRequest.odd (fun j => (i j).setup) mode card room low gap
  exact ⟨w, FamilyRequest.cost i hw, one⟩

#print axioms FamilyRequest.Cost
#print axioms FamilyRequest.cost
#print axioms FamilyRequest.odd

end Andreev.Bit
