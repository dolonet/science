import GateField
import OddRequest

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

variable {I : Type*} (i : I → FieldRequest)

attribute [local instance] FieldRequest.fieldFin

/-- The extension degree is read from the polynomial description. -/
theorem FieldRequest.matrix
    (hr : ∀ j, 2 ≤ (i j).f.natDegree)
    (fit : ∀ j, (i j).f.natDegree * (i j).s ^ 2 ≤ (i j).p)
    (low : ∀ j, (i j).f.natDegree * (i j).s ^ 2 ≤ (i j).k + 1)
    (gap : ∀ j, 2 * (i j).s ^ 2 + 1 ≤ Q (i j).f - (i j).k) :
    ∃ t : ∀ j, (i j).Table,
      SingleTime (fun j => (i j).word) (fun j => (i j).number) t ∧
      ∀ j u b, ((t j).symbols u b).card = 1 := by
  have env := WordTime.self (fun j => (i j).word)
  exact MatrixGate.of_order (p := fun j => (i j).p) (C := fun j => (i j).c)
    (a := fun _ => 1) (r := fun j => (i j).f.natDegree)
    (FieldRequest.field_time.pull i env) env.right.right.left.left (WordTime.fixed _ (marks 1))
    env.right.right.left.right.left hr
    (fun j => by rw [card_residue, one_mul]) env.left env.right.left
    (fun j => (i j).hs) (fun j => (i j).hm) env.right.right.right.right
    (fun j => by rw [pow_one]; exact fit j) low
    (fun j => by rw [card_residue]; exact gap j)

#print axioms FieldRequest.matrix

end Andreev.Bit
