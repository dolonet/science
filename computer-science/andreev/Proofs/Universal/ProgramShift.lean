import ControlTime
import InverseColumns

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

variable [Fintype A] {k : ∀ i, Numbering (K i)} {b : ∀ i, Numbering (B i)}
    {x : I → List A} {num : Numbering Bit}
    {c : ∀ i, ControlData (S i) (l i) (hk i) (M i) (a i) (π i)}

theorem ControlTime.checkSize (h : ControlTime x k b num c) (ks : SizeTime x k) :
    SizeTime x (fun i => checkNumber (k i) (c i).checks) :=
  h.checks.sizeSubtype (h.outside.sizeSubtype ks)

theorem ControlTime.switchSize (h : ControlTime x k b num c) (ks : SizeTime x k) :
    SizeTime x (fun i => switchNumber (k i) (c i).switches) :=
  h.switches.sizeSubtype (h.checkSize ks)

theorem ControlTime.apply (h : ControlTime x k b num c) (ks : SizeTime x k) (bs : SizeTime x b)
    {u : ∀ i, (c i).switches → Bit}
    (hu : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) u) :
    MapTime x b (fun _ => num) (fun i => (c i).shift (u i)) := by
  letI : ∀ i, Fintype (c i).switches := fun i =>
    Fintype.ofEquiv _ (switchNumber (k i) (c i).switches).elem
  exact h.shift.forwardColumns (fun i => (c i).shift) bs (h.switchSize ks)
    (FieldTime.fixedField num) hu

theorem ControlTime.inverse (h : ControlTime x k b num c) (ks : SizeTime x k) (bs : SizeTime x b)
    {v : ∀ i, B i → Bit} (hv : MapTime x b (fun _ => num) v) :
    MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num)
      (fun i => (c i).shift.symm (v i)) := by
  letI : ∀ i, Fintype (c i).switches := fun i =>
    Fintype.ofEquiv _ (switchNumber (k i) (c i).switches).elem
  exact h.shift.inverseColumns (fun i => (c i).shift) bs (h.switchSize ks)
    (FieldTime.fixedField num) hv

#print axioms ControlTime.checkSize
#print axioms ControlTime.switchSize
#print axioms ControlTime.apply
#print axioms ControlTime.inverse

end Andreev.Bit
