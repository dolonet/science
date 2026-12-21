import WideTime
import WideRoom
import LayerTime

namespace Andreev.Bit.WideInput

open DG285.Membership.FieldInput Andreev.Unroll

noncomputable def raw (i : WideInput) :=
  wordPair (circuitWord i.a.c) (wordPair (marks i.a.s)
    (wordPair (wordPair (marks i.a.p) (wordPair (marks i.a.f.natDegree) (numericTable (lowerArray i.a.f))))
      (wordPair (marks (Q i.a.f)) (marks i.cap))))

def Canonical (i : WideInput) : Prop := i.a.k = min i.cap (Q i.a.f / 3)

theorem raw_time {I : Type*} (s : I → WideInput) (can : ∀ i, (s i).Canonical) :
    WordTime (fun i => (s i).raw) (fun i => (s i).word) := by
  have source : WordTime (fun i => (s i).raw) (fun i => (s i).raw) := by
    simpa only [List.map_id] using WordTime.map (fun i => (s i).raw) id
  unfold raw at source
  have order := source.right.right.right.left
  have cap := source.right.right.right.right
  have cutoff := cap.min (order.div (WordTime.fixed (fun i => (s i).raw) (marks 3)))
  have initial : WordTime (fun i => (s i).raw) (fun i => marks (s i).a.k) :=
    cutoff.congr (fun _ => rfl) (fun i => congrArg marks (can i).symm)
  exact (source.left.pair (source.right.left.pair
    (source.right.right.left.pair (order.pair initial)))).pair cap

theorem raw_length (i : WideInput) : i.raw.length ≤ i.word.length := by
  simp only [raw, word, BuildInput.word, wordPair_length, marks_length]
  omega

end Andreev.Bit.WideInput

#print axioms Andreev.Bit.WideInput.raw_time
#print axioms Andreev.Bit.WideInput.raw_length
