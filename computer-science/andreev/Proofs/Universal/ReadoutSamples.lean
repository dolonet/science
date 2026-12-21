import ExternalTime
import AddressSetTime
import PairSolve
import RootSampleTime
import NetTime

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R B : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (F i)] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {n m : I → ℕ} {a : ∀ i, F i ≃ₗ[Bit] (Fin (m i) → Bit)}
  {b : ∀ i, Numbering (B i)} {π : ∀ i, B i ↪ R i × Fin (m i)}

theorem RowTime.readoutTable (h : RowTime x e z f k S) (fs : SizeTime x f) (ops : FieldTime x k)
    (ns : WordTime x (fun i => marks (n i))) (ms : WordTime x (fun i => marks (m i)))
    (bs : SizeTime x b) (num : Numbering Bit)
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num) (fun i v j => a i v j))
    (whereBit : MapTime x b (fun i => (e i).prod (Numbering.fin (m i)))
      (fun i j => ((S i).site (.inr (π i j).1), (π i j).2))) :
    MatrixTime x b (fun i => (Numbering.fin (n i)).prod (k i)) (fun _ => num)
      (fun i r c => (S i).readout (n i) (a i) (π i) (allMono (K i) (n i) c) r) := by
  have bitSize : SizeTime x (fun _ => num) := (FieldTime.fixedField num).size
  refine MatrixTime.build _ bs ((SizeTime.fin ns).prod ops.size) bitSize ?_
  intro J C _ y s r c env hr hc
  have time := h.pull s env
  have field := ops.pull s env
  have width := (SizeTime.fin ms).pull s env
  have fSize := fs.pull s env
  have selected := (whereBit.pull s env).apply ((h.xs.pull s env).prod width) hr
  have site := selected.fst width
  have address := (time.siteAddress field.size).apply field.size site
  have sample := field.rootSampleMono address (hc.fst field.size) (hc.snd field.size)
  have reading := time.sampleSite field.size fSize site sample
  exact (bits.pull s env).apply width (bitSize.pull s env) (reading.snd fSize) (selected.snd width)

#print axioms Andreev.Bit.RowTime.readoutTable

end Andreev.Bit
