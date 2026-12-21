import RecoverCoeffs

namespace Andreev.Bit

open Andreev.Projection

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {z : ∀ i, Numbering (K i)} {k : I → ℕ} {P : ∀ i, BoundedPolynomial (K i) (k i)}

/-- In degree below the field size, a value table and a coefficient tape
are interchangeable at polynomial cost. -/
theorem FieldTime.values_iff (h : FieldTime x z) (degree : WordTime x (fun i => marks (k i)))
    (small : ∀ i, k i < Fintype.card (K i)) :
    MapTime x z z (fun i a => (P i).val.eval a) ↔
      WordTime x (fun i => bitTape (z i).elem (P i)) := by
  have addr : MapTime x z z (fun _ a => a) := by
    refine MapTime.build _ h.size h.size ?_
    intro J B _ y s v _env arg
    exact arg
  exact ⟨h.recoverTape h.size degree addr (fun _ => Function.injective_id) small,
    h.evaluateRows h.size degree addr⟩

#print axioms FieldTime.values_iff

end Andreev.Bit
