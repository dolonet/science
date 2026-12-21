import ChosenControls
import OutsideSamples

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type}
  {F K X Y D R B : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (F i)] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (D i)] [∀ i, Fintype (B i)]
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {l m : I → ℕ} {a : ∀ i, F i ≃ₗ[Bit] (Fin (m i) → Bit)}
  {π : ∀ i, B i ↪ R i × Fin (m i)}
  {hk : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)}
  {M : ∀ i, (X i → F i) →ₗ[F i] (X i → F i)}

noncomputable def checkNumber {K : Type} (k : Numbering K) {T : Finset K}
    (L : Set (Outside T)) : Numbering L := (outsideNumber k T).subtype (fun r => r ∈ L)

noncomputable def switchNumber {K : Type} (k : Numbering K) {T : Finset K}
    {L : Set (Outside T)} (J : Set L) : Numbering J := (checkNumber k L).subtype (fun r => r ∈ J)

/-- The selected checks are indexed in order among the outside addresses.
The shift table contains one column for each switch in that same order. -/
structure ControlTime (x : I → List A) (k : ∀ i, Numbering (K i))
    (b : ∀ i, Numbering (B i)) (num : Numbering Bit)
    (c : ∀ i, ControlData (S i) (l i) (hk i) (M i) (a i) (π i)) : Prop where
  outside : TestTime x k (fun i r => r ∉ T i)
  checks : TestTime x (fun i => outsideNumber (k i) (T i)) (fun i r => r ∈ (c i).checks)
  switches : TestTime x (fun i => checkNumber (k i) (c i).checks)
    (fun i r => r ∈ (c i).switches)
  shift : MatrixTime x b (fun i => switchNumber (k i) (c i).switches) (fun _ => num)
    (fun i y r => (c i).shift (Pi.basisFun Bit (c i).switches r) y)

#print axioms ControlTime
#print axioms checkNumber
#print axioms switchNumber

end Andreev.Bit
