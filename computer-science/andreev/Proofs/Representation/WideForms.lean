import DropTime
import DropForm

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {h p u : I → ℕ} [∀ i, Fact (p i).Prime] [∀ i, CharP (K i) (p i)]
  [∀ i, Algebra (ZMod (p i)) (K i)]
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (ZMod (p i))}

/-- Uniformly choose any requested number of readings below the field dimension. -/
theorem FieldTime.wideForms (field : FieldTime x z) (prime : FieldTime x f)
    (base : WordTime x (fun i => marks (p i))) (dim : WordTime x (fun i => marks (h i)))
    (e : ∀ i, K i ≃ₗ[ZMod (p i)] (Fin (h i) → ZMod (p i)))
    (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f (fun i a j => e i a j))
    (width : WordTime x (fun i => marks (u i))) (hu : ∀ i, u i < h i)
    (hq : ∀ i, Fintype.card (K i) = p i ^ h i) :
    ∃ η ℓ : ∀ i, K i →ₗ[ZMod (p i)] (Fin (u i) → ZMod (p i)),
      (∀ i, Function.Surjective (ℓ i)) ∧ (∀ i a, η i (a ^ p i - a) = ℓ i a) ∧
      MatrixTime x z (fun i => Numbering.fin (u i)) f (fun i a j => η i a j) ∧
      MatrixTime x z (fun i => Numbering.fin (u i)) f (fun i a j => ℓ i a j) := by
  obtain ⟨j,hj,before,after⟩ := field.dropTime prime base dim e coord width hu
    (fun i => exists_drop (e i) (hq i) (Nat.zero_lt_of_lt (hu i)))
  choose η ℓ onto he form using fun i => drop_form (e i) (hq i) (hu i) (j i) (hj i)
  refine ⟨η,ℓ,onto,he,?_,?_⟩
  · have eq (i : I) (a : K i) (k : Fin (u i)) :
        η i a k = e i a (dropReadIndex (hu i) (j i) k) := form i a k
    simp_rw [eq]
    exact before
  · have eq (i : I) (a : K i) (k : Fin (u i)) :
        ℓ i a k = e i (a ^ p i - a) (dropReadIndex (hu i) (j i) k) := by
      rw [← he]
      exact form i _ k
    simp_rw [eq]
    exact after

#print axioms FieldTime.wideForms

end Andreev.Bit
