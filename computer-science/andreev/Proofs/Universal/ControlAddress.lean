import ProgramShift
import KeptChecks
import ImageRows
import RoutePredicate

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

theorem ControlTime.checkAddress (h : ControlTime x k b num c) (ks : SizeTime x k) :
    MapTime x (fun i => checkNumber (k i) (c i).checks) k
      (fun i => (c i).checkAddress) := by
  refine MapTime.build _ (h.checkSize ks) ks ?_
  intro J C _ y s j env arg
  have os := h.outside.pull s env
  have sz := ks.pull s env
  exact os.subtypeVal sz ((h.checks.pull s env).subtypeVal (os.sizeSubtype sz) arg)

theorem ControlTime.switchAddress (h : ControlTime x k b num c) (ks : SizeTime x k) :
    MapTime x (fun i => switchNumber (k i) (c i).switches) k
      (fun i => (c i).switchAddress) := by
  refine MapTime.build _ (h.switchSize ks) ks ?_
  intro J C _ y s j env arg
  have member := (h.switches.pull s env).subtypeVal ((h.checkSize ks).pull s env) arg
  exact ((h.checkAddress ks).pull s env).apply (ks.pull s env) member

theorem ControlTime.kept (h : ControlTime x k b num c) (ks : SizeTime x k) :
    TestTime x k (fun i r => r ∈ (c i).kept) := by
  classical
  letI : ∀ i, Fintype (c i).checks := fun i => Fintype.ofFinite _
  have ext := (h.checkAddress ks).imageSet (h.checkSize ks) ks
  refine TestTime.build _ ks ?_
  intro J C _ y s r env arg
  have notOut := ((h.outside.pull s env).apply arg).truthNot
  have add := (ext.pull s env).apply arg
  simpa only [ControlData.mem_kept, Finset.mem_image, Finset.mem_univ, true_and,
    not_not] using notOut.truthOr add

#print axioms ControlTime.checkAddress
#print axioms ControlTime.switchAddress
#print axioms ControlTime.kept

end Andreev.Bit
