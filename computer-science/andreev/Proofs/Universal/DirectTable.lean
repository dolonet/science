import DirectEquations
import AddressSetTime
import BlockTables
import SolvePolynomial
import AppendValues

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {l : I → ℕ}

theorem RowTime.directTable (h : RowTime x e z f k S) (fs : SizeTime x f)
    (ops : FieldTime x k) (ls : WordTime x (fun i => marks (l i))) :
    MatrixTime x (fun i => (e i).sum (z i)) (fun i => (Numbering.fin (l i)).prod (k i)) f
      (fun i => generatorMatrix (allMono (K i) (l i)) (directEquations (S i) (l i))) := by
  have cs := (SizeTime.fin ls).prod ops.size
  refine MatrixTime.joinRows h.xs h.ys cs fs ?_ ?_
  · refine MatrixTime.build _ h.xs cs fs ?_
    intro J B _ y s r c env hr hc
    have rows := h.pull s env
    have field := ops.pull s env
    have small := fs.pull s env
    have addr := (rows.siteAddress field.size).apply field.size hr
    have v := field.mul (hc.snd field.size)
      (field.pow addr (n := fun j => (c j).1.val) (hc.fst field.size))
    simp only [generatorMatrix, direct_first, RowSystem.polyFirst, allMono_eval]
    exact (rows.sampleSite field.size small hr v).fst small
  · refine MatrixTime.build _ h.ys cs fs ?_
    intro J B _ y s r c env hr hc
    have rows := h.pull s env
    have field := ops.pull s env
    have addr := (rows.auxAddress field.size).apply field.size hr
    have v := field.mul (hc.snd field.size)
      (field.pow addr (n := fun j => (c j).1.val) (hc.fst field.size))
    simp only [generatorMatrix, direct_aux, RowSystem.polyAuxiliary, allMono_eval]
    exact rows.sampleAux field.size (fs.pull s env) hr v

#print axioms RowTime.directTable

end Andreev.Bit
