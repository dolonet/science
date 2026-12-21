import PickRows
import TruthTime

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {k : ∀ i, Numbering (K i)} {n j : I → ℕ}
  {P Q M : ∀ i, Matrix (Fin (n i)) (Fin (n i)) (K i)} {p : ∀ i, Fin (n i) → Prop}

/-- Serialize a rowwise choice of matrices using the cutoff and selection bits. -/
theorem MatrixTime.mix
    (h : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k P)
    (hq : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k Q)
    (hm : MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k M)
    (size : WordTime x (fun i => marks (n i))) (field : FieldTime x k)
    (index : WordTime x (fun i => marks (j i)))
    (bits : TestTime x (fun i => Numbering.fin (n i)) p) :
    MatrixTime x (fun i => Numbering.fin (n i)) (fun i => Numbering.fin (n i)) k
      (fun i => mixRows (P i) (Q i) (M i) (j i) (p i)) := by
  refine MatrixTime.build _ size size field.size ?_
  intro J B _ y s r c env hr hc
  have width : SizeTime x (fun i => Numbering.fin (n i)) := size
  have cols := width.pull s env
  have sz := field.size.pull s env
  have row : WordTime y (fun t => marks (r t).val) := hr
  have cutoff := WordTime.ofDecide (row.lt (env.trans (index.reindex s)))
  have select := (bits.pull s env).apply hr
  have first := (h.pull s env).apply cols sz hr hc
  have second := (hq.pull s env).apply cols sz hr hc
  have rest := (hm.pull s env).apply cols sz hr hc
  unfold ValueTime
  refine cutoff.truthCases ?_ ?_
  · refine (select.reindex Subtype.val).truthCases ?_ ?_
    · refine (second.reindex fun t => t.val.val).congr (fun _ => rfl) ?_
      intro t
      simp only [mixRows, if_pos t.val.property, if_pos t.property]
    · refine (first.reindex fun t => t.val.val).congr (fun _ => rfl) ?_
      intro t
      simp only [mixRows, if_pos t.val.property, if_neg t.property]
  · refine (rest.reindex Subtype.val).congr (fun _ => rfl) ?_
    intro t
    simp only [mixRows, if_neg t.property]

#print axioms Andreev.Bit.MatrixTime.mix

end Andreev.Bit
