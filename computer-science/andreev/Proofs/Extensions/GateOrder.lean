import ExtensionTime

namespace Andreev.MatrixGate

open Andreev.Bit

/-- Compute the subfield order in unary within the ambient field's size bound. -/
theorem subfield_size {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {k : ∀ i, Numbering (K i)} {p a r : I → ℕ} [∀ i, Fact (p i).Prime]
    (h : FieldTime x k) (prime : WordTime x (fun i => marks (p i)))
    (exponent : WordTime x (fun i => marks (a i))) (hr : ∀ i, 2 ≤ r i)
    (card : ∀ i, Fintype.card (K i) = p i ^ (a i * r i)) :
    WordTime x (fun i => marks (p i ^ a i)) := by
  classical
  obtain ⟨bound, hbound⟩ := h.size.order.size
  have pos (i : I) : 0 < p i := (Fact.out : (p i).Prime).pos
  refine WordTime.powBounded bound prime exponent pos ?_
  intro i
  have le : a i ≤ a i * r i := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a i) ((by decide : 1 ≤ 2).trans (hr i))
  have limit := hbound i
  rw [marks_length, card i] at limit
  exact (Nat.pow_le_pow_right (pos i) le).trans limit

#print axioms Andreev.MatrixGate.subfield_size

end Andreev.MatrixGate
