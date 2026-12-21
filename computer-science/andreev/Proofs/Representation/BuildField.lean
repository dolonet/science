import FieldTime
import BuildInput
import ExtensionOps
import MonicInput
import PrimeOps

namespace Andreev.Bit

open DG285.Membership.FieldInput Polynomial

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {p : I → ℕ} [∀ i, Fact (p i).Prime] {f : ∀ i, Polynomial (ZMod (p i))}

theorem prime_field_time (base : WordTime x (fun i => marks (p i))) :
    FieldTime x (fun i => Numbering.ofEquiv (primeIndex (p i))) := by
  letI : ∀ i, NeZero (p i) := fun _ => inferInstance
  have ops := WordTime.residueOps base
  exact ⟨base,ops.left,ops.right⟩

theorem extension_field_time [∀ i, Fact (Irreducible (f i))]
    (monic : ∀ i, (f i).Monic)
    (base : WordTime x (fun i => marks (p i)))
    (degree : WordTime x (fun i => marks (f i).natDegree))
    (lower : WordTime x (fun i => numericTable (lowerArray (f i))))
    (order : WordTime x (fun i => marks (Q (f i)))) :
    FieldTime x (fun i => Numbering.ofEquiv (index (f i) (monic i))) := by
  have modulus := PolyCost.ofMonic monic base degree lower
  have ops := WordTime.extensionOps monic modulus base degree order
  exact ⟨order,ops.left,ops.right⟩

noncomputable def BuildInput.number (i : BuildInput) : Numbering (AdjoinRoot i.f) :=
  Numbering.ofEquiv (index i.f i.monic)

theorem BuildInput.field_time : FieldTime BuildInput.word BuildInput.number := by
  have h := WordTime.self BuildInput.word
  have hd := h.right.right.left
  exact extension_field_time (p := BuildInput.p) (f := BuildInput.f) BuildInput.monic
    hd.left hd.right.left hd.right.right h.right.right.right.left

theorem BuildInput.prime_time : FieldTime BuildInput.word
    (fun i => Numbering.ofEquiv (primeIndex i.p)) :=
  prime_field_time (p := BuildInput.p) (WordTime.self BuildInput.word).right.right.left.left

#print axioms prime_field_time
#print axioms extension_field_time
#print axioms BuildInput.field_time
#print axioms BuildInput.prime_time

end Andreev.Bit
