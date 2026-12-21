import PrefixRows
import FieldInverse
import SearchNumber
import TruthTime

namespace Andreev.Bit

open Andreev.Signs

/-- Test membership in the difference set of a numbered prefix. -/
theorem FieldTime.differences {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)}
    {M : I → ℕ} (field : FieldTime x z) (size : WordTime x (fun i => marks (M i))) :
    TestTime x z (fun i a => a ∈ Andreev.Signs.differences (prefixRows (z i) (M i))) := by
  refine TestTime.build _ field.size ?_
  intro J B _ y s a env ha
  have fieldJ := field.pull s env
  have pairSize := fieldJ.size.prod fieldJ.size
  have test : TestTime y (fun j => (z (s j)).prod (z (s j)))
      (fun j p => ((z (s j)).rank p.1).val < M (s j) ∧
        ((z (s j)).rank p.2).val < M (s j) ∧ p.1 - p.2 = a j) := by
    refine TestTime.build _ pairSize ?_
    intro L C _ w t p old hp
    have fieldL := fieldJ.pull t old
    have left := hp.fst fieldL.size
    have right := hp.snd fieldL.size
    have cap := old.trans ((env.trans (size.reindex s)).reindex t)
    exact (left.lt cap).ofDecide.truthAnd
      ((right.lt cap).ofDecide.truthAnd ((fieldL.sub left right).eq (ha.pull t old)))
  refine (test.any pairSize).congr (fun _ => rfl) ?_
  intro j
  congr 1
  apply congrArg truthBit
  apply propext
  rw [mem_differences]
  simp only [mem_prefix]
  constructor
  · rintro ⟨⟨b, c⟩, hb, hc, h⟩
    exact ⟨b, hb, c, hc, h⟩
  · rintro ⟨b, hb, c, hc, h⟩
    exact ⟨(b, c), hb, hc, h⟩

#print axioms Andreev.Bit.FieldTime.differences

end Andreev.Bit
