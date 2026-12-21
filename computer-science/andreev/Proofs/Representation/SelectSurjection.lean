import GraphTable
import BuildSquare
import ReadMap
import MatrixTime
import MappedEval

namespace Andreev.Bit

/-- Select the least numbered row that takes every value in the output numbering. -/
theorem MatrixTime.firstOnto {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {R C D : I → Type} {r : ∀ i, Numbering (R i)} {c : ∀ i, Numbering (C i)}
    {d : ∀ i, Numbering (D i)} {M : ∀ i, Matrix (R i) (C i) (D i)}
    (h : MatrixTime x r c d M) (rows : SizeTime x r) (cols : SizeTime x c)
    (size : SizeTime x d) (ex : ∀ i, ∃ a : R i, Function.Surjective (M i a)) :
    ∃ a : ∀ i, R i, ValueTime x r a ∧ ∀ i, Function.Surjective (M i (a i)) := by
  let onto (i : I) (a : R i) := Function.Surjective (M i a)
  have test : TestTime x r onto := by
    refine TestTime.build onto rows ?_
    intro J B _ y s a env ha
    have row := (h.pull s env).row (cols.pull s env) (size.pull s env) ha
    have covered : TestTime y (fun j => d (s j))
        (fun j b => ∃ k : C (s j), M (s j) (a j) k = b) := by
      refine TestTime.build _ (size.pull s env) ?_
      intro T E _ z t b old hb
      have preimage : TestTime z (fun l => c (s (t l)))
          (fun l k => M (s (t l)) (a (t l)) k = b l) := by
        refine TestTime.build _ ((cols.pull s env).pull t old) ?_
        intro U F _ w u k input hk
        have table := (row.pull t old).pull u input
        have width := ((size.pull s env).pull t old).pull u input
        exact (table.apply width hk).eq (hb.pull u input)
      exact preimage.any ((cols.pull s env).pull t old)
    exact covered.all (size.pull s env)
  exact ⟨fun i => (r i).first (onto i) (ex i), test.first rows ex,
    fun i => (r i).first_spec (onto i) (ex i)⟩

#print axioms MatrixTime.firstOnto

end Andreev.Bit
