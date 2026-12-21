import ArrayRule
import MatrixTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {v : ∀ i, F i} {num : Numbering Bit}

private theorem MatrixTime.readRank {Q : I → Type} {qnum : ∀ i, Numbering (Q i)}
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num)
      (fun i w j => (e i).coord w j))
    (ms : WordTime x (fun i => marks (m i))) (qs : SizeTime x qnum)
    (fit : ∀ i, (qnum i).size ≤ m i) (val : ValueTime x f v) :
    MapTime x qnum (fun _ => Numbering.bool) (fun i q =>
      scalarBit.symm ((e i).coord (v i)
        (Fin.castLE (fit i) ((qnum i).rank q)))) := by
  refine MapTime.build _ qs (WordTime.fixed x _) ?_
  intro J B _ y r q env arg
  have col : ValueTime y (fun j => Numbering.fin (m (r j)))
      (fun j => Fin.castLE (fit (r j)) ((qnum (r j)).rank (q j))) := arg
  have b := (bits.pull r env).apply (env.trans (ms.reindex r)) (WordTime.fixed y _)
    (val.pull r env) col
  exact (b.toSymbol.trans (WordTime.symbol _ (fun t => [scalarBit.symm t]))).toValue
    Numbering.bool

theorem MatrixTime.unpackRecord
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num)
      (fun i w j => (e i).coord w j))
    (ms : WordTime x (fun i => marks (m i))) (layout : LayoutTime x s d)
    (room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i) (val : ValueTime x f v) :
    MapTime x (fun i => signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => (e i).unpackRecord (room i) (v i) q.1 q.2) :=
  bits.readRank ms layout.signalSize (fun i => by
    rw [signal_width]
    have := room i
    omega) val

theorem MatrixTime.panelRead
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num)
      (fun i w j => (e i).coord w j))
    (ms : WordTime x (fun i => marks (m i))) (layout : LayoutTime x s d)
    (room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i) (val : ValueTime x f v) :
    MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool)
      (fun i => (e i).panelRead (room i) (v i)) :=
  bits.readRank ms layout.panelSize (fun i => (panel_width (d i)).le.trans (room i)) val

end Andreev.Bit

#print axioms Andreev.Bit.MatrixTime.unpackRecord
#print axioms Andreev.Bit.MatrixTime.panelRead
