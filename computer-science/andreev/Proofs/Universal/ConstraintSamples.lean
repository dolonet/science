import ExternalTime
import AddressSetTime
import PairSolve
import RootSampleTime
import ReadingBits
import BlockTables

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
  {d : ∀ i, Numbering (D i)} {b : ∀ i, Numbering (B i)} {π : ∀ i, B i ↪ R i × Fin (m i)}

/-- The binary constraint matrix evaluated on all coefficient monomials. -/
theorem RowTime.constraintsTable (h : RowTime x e z f k S) (fs : SizeTime x f) (ops : FieldTime x k)
    (ns : WordTime x (fun i => marks (n i))) (ms : WordTime x (fun i => marks (m i)))
    (ds : SizeTime x d) (num : Numbering Bit)
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num) (fun i v j => a i v j))
    (data : MapTime x d e (fun i j => (S i).site (.inl j))) :
    MatrixTime x (fun i => ((e i).prod (Numbering.fin (m i))).sum
      (((z i).prod (Numbering.fin (m i))).sum ((d i).prod (Numbering.fin (m i)))))
      (fun i => (Numbering.fin (n i)).prod (k i)) (fun _ => num)
      (fun i r c => readingBits (X i) (Y i) (D i) (a i)
        ((S i).constraints (n i) (allMono (K i) (n i) c)) r) := by
  let M (i : I) : Matrix (X i × Fin (m i) ⊕ Y i × Fin (m i) ⊕ D i × Fin (m i))
      (Fin (n i) × K i) Bit := fun r c =>
    readingBits (X i) (Y i) (D i) (a i) ((S i).constraints (n i) (allMono (K i) (n i) c)) r
  have exponentSize : SizeTime x (fun i => Numbering.fin (n i)) := ns
  have coordSize : SizeTime x (fun i => Numbering.fin (m i)) := ms
  have columns := exponentSize.prod ops.size
  have firstRows := h.xs.prod coordSize
  have auxRows := h.ys.prod coordSize
  have dataRows := ds.prod coordSize
  have bitSize := (FieldTime.fixedField (x := x) num).size
  refine MatrixTime.joinRows (M := M) firstRows (auxRows.sum dataRows) columns bitSize
    (MatrixTime.build _ firstRows columns bitSize ?_)
    (MatrixTime.joinRows (M := fun i r c => M i (.inr r) c) auxRows dataRows columns bitSize
      (MatrixTime.build _ auxRows columns bitSize ?_)
      (MatrixTime.build _ dataRows columns bitSize ?_))
  all_goals
    intro J C _ y s r c env hr hc
    have row := h.pull s env
    have field := ops.pull s env
    have baseSize := fs.pull s env
    have width := coordSize.pull s env
    have index := hr.snd width
    have exponent := hc.fst field.size
    have coeff := hc.snd field.size
  · have site := hr.fst width
    have address := ((h.siteAddress ops.size).pull s env).apply field.size site
    have value := field.rootSampleMono address exponent coeff
    have readings := row.sampleSite field.size baseSize site value
    exact (bits.pull s env).apply width (bitSize.pull s env) (readings.fst baseSize) index
  · have aux := hr.fst width
    have address := ((h.auxAddress ops.size).pull s env).apply field.size aux
    have value := field.rootSampleMono address exponent coeff
    have reading := row.sampleAux field.size baseSize aux value
    exact (bits.pull s env).apply width (bitSize.pull s env) reading index
  · have site := (data.pull s env).apply row.xs (hr.fst width)
    have address := ((h.siteAddress ops.size).pull s env).apply field.size site
    have value := field.rootSampleMono address exponent coeff
    have readings := row.sampleSite field.size baseSize site value
    exact (bits.pull s env).apply width (bitSize.pull s env) (readings.snd baseSize) index

#print axioms Andreev.Bit.RowTime.constraintsTable

end Andreev.Bit
