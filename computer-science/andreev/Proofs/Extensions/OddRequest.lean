import FieldRequest
import OddTimed
import SingleCost

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

variable {I : Type*} (i : I → FieldRequest)
  {t : ∀ j, (i j).Table}

attribute [local instance] FieldRequest.fieldFin

theorem FieldRequest.cost
    (h : SingleTime (fun j => (i j).word) (fun j => (i j).number) t) :
    SingleCost (fun j => (i j).word) (fun j => (i j).number) t := by
  have env := WordTime.self (fun j => (i j).word)
  exact h.cost (FieldRequest.field_time.pull i env)
    (circuitWord_inputCount_time (C := fun j => (i j).c) env.left) env.right.right.right.right
    (fun j => (i j).inputs_le) (fun j => (i j).below) (c := 21) (fun j => (i j).word_length)

/-- The exponent parameter is a promise. It is absent from the input word. -/
theorem FieldRequest.odd {a : I → ℕ}
    (mode : ∀ j, a j = 1 ∨ a j = 2)
    (card : ∀ j, Q (i j).f = (i j).p ^ (a j * 2))
    (room : ∀ j, 2^67 * (i j).s ≤ (i j).p ^ a j)
    (low : ∀ j, 1600000 * (i j).s ≤ (i j).k)
    (gap : ∀ j, 1600000 * (i j).s ≤ Q (i j).f - (i j).k) :
    ∃ t : ∀ j, (i j).Table,
      SingleTime (fun j => (i j).word) (fun j => (i j).number) t ∧
      ∀ j u b, ((t j).symbols u b).card = 1 := by
  have env := WordTime.self (fun j => (i j).word)
  exact OddPack.timed_table (p := fun j => (i j).p) (C := fun j => (i j).c)
    (FieldRequest.field_time.pull i env) env.right.right.left.left mode
    (fun j => (card_residue _ (i j).monic).trans (card j)) env.left env.right.left
    (fun j => (i j).hs) (fun j => (i j).hm) env.right.right.right.right room low
    (fun j => by rw [card_residue]; exact gap j)

#print axioms FieldRequest.cost
#print axioms FieldRequest.odd

end Andreev.Bit
