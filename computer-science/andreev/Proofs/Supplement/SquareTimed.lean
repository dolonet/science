import MatrixRequest

namespace Andreev.Bit

open DG285.Membership.FieldInput

variable {I : Type*} (i : I → FieldRequest)
attribute [local instance] FieldRequest.fieldFin

/-- The subfield degree comes from the modulus itself. -/
theorem FieldRequest.otherSquare {a : I → ℕ}
    (deg : ∀ j, (i j).f.natDegree = a j * 2)
    (fit : ∀ j, 2 * (i j).s ^ 2 ≤ (i j).p ^ a j)
    (low : ∀ j, 2 * (i j).s ^ 2 ≤ (i j).k + 1)
    (gap : ∀ j, 2 * (i j).s ^ 2 + 1 ≤ Q (i j).f - (i j).k) :
    ∃ t : ∀ j, (i j).Table,
      SingleCost (fun j => (i j).word) (fun j => (i j).number) t ∧
      ∀ j u b, ((t j).symbols u b).card = 1 := by
  have env := WordTime.self (fun j => (i j).word)
  have half : WordTime (fun j => (i j).word) (fun j => marks (a j)) := by
    refine (env.right.right.left.right.left.div (WordTime.fixed _ (marks 2))).congr
      (fun _ => rfl) ?_
    intro j
    rw [deg,Nat.mul_div_cancel _ (by decide : 0 < 2)]
  obtain ⟨t,time,one⟩ := MatrixGate.of_order (p := fun j => (i j).p)
    (C := fun j => (i j).c) (r := fun _ => 2)
    (FieldRequest.field_time.pull i env) env.right.right.left.left half
    (WordTime.fixed _ (marks 2)) (fun _ => le_rfl)
    (fun j => by rw [card_residue,deg]) env.left env.right.left
    (fun j => (i j).hs) (fun j => (i j).hm) env.right.right.right.right
    fit low (fun j => by rw [card_residue]; exact gap j)
  exact ⟨t,FieldRequest.cost i time,one⟩

#print axioms FieldRequest.otherSquare

end Andreev.Bit
