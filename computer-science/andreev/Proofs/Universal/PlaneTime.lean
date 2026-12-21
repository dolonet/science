import ControlAddress
import ExternalTime
import PadRows
import MatrixTime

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

theorem ControlTime.planes [∀ i, DecidableEq (K i)] {Z : ∀ i, Finset (K i)}
    (h : ControlTime x k b num c) (field : FieldTime x k)
    (ms : WordTime x (fun i => marks (m i)))
    (ht : TestTime x k (fun i r => r ∈ T i))
    (zeros : TestTime x k (fun i r => r ∈ Z i)) :
    MatrixTime x (fun i => switchNumber (k i) (c i).switches) k (fun _ => num)
      (fun i j v => symbolCheck (hk i) (T i) ((c i).switchAddress j)
        (v / (Andreev.rootProduct (Z i)).eval ((c i).switchAddress j))) := by
  refine MatrixTime.build _ (h.switchSize field.size) field.size
    (WordTime.fixed x (marks num.size)) ?_
  intro J C _ y s j v env hj hv
  have fld := field.pull s env
  have address := ((h.switchAddress field.size).pull s env).apply fld.size hj
  have scale := ((field.rootValues zeros).pull s env).apply fld.size address
  exact fld.symbolCheck (fun i => hk (s i)) (env.trans (ms.reindex s)) num (ht.pull s env)
    address (fld.div hv scale)

end Andreev.Bit

#print axioms Andreev.Bit.ControlTime.planes
