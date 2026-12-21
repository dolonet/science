import RawWord
import FieldArithmetic
import WordPower

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

theorem WordTime.bitDigit {n v j : I → ℕ}
    (width : WordTime x (fun i => marks (2 ^ n i)))
    (vs : WordTime x (fun i => marks (v i)))
    (js : WordTime x (fun i => marks (j i))) (lt : ∀ i, j i < n i) :
    WordTime x (fun i => [(v i).testBit (j i)]) := by
  obtain ⟨p, bound⟩ := width.size
  have power : WordTime x (fun i => marks (2 ^ j i)) := by
    refine WordTime.powBounded p (WordTime.fixed x (marks 2)) js (fun _ => by decide) ?_
    intro i
    exact (Nat.pow_le_pow_right (by decide) (lt i).le).trans
      (by simpa only [marks_length] using bound i)
  have parity := (vs.div power).mod (WordTime.fixed x (marks 2))
  simpa only [Nat.testBit_to_div_mod] using parity.equal (WordTime.fixed x (marks 1))

theorem FieldTime.rawWord {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
    {f : ∀ i, Numbering (F i)} {a : ∀ i, F i} {n v : I → ℕ}
    (field : FieldTime x f) (alpha : ValueTime x f a)
    (ns : WordTime x (fun i => marks (n i)))
    (width : WordTime x (fun i => marks (2 ^ n i)))
    (vs : WordTime x (fun i => marks (v i))) :
    ValueTime x f (fun i => Andreev.Bit.rawWord (a i) (n i) (v i)) := by
  unfold Andreev.Bit.rawWord
  refine field.sumFin ns (fun i j => scalarBit ((v i).testBit j.val) • a i ^ j.val) ?_
  intro J B _ y s j env idx
  have ops := field.pull s env
  have power := ops.pow (alpha.pull s env) idx
  have bit := (env.trans (width.reindex s)).bitDigit
    (env.trans (vs.reindex s)) idx (fun t => (j t).isLt)
  refine (ValueTime.cond bit power ops.zero).congr (fun _ => rfl) ?_
  intro t
  apply congrArg (fun z => marks ((f (s t)).rank z).val)
  cases h : (v (s t)).testBit (j t).val <;>
    simp [h, show scalarBit false = 0 from rfl, show scalarBit true = 1 from rfl]

#print axioms Andreev.Bit.WordTime.bitDigit
#print axioms Andreev.Bit.FieldTime.rawWord

end Andreev.Bit
