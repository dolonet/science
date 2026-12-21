import CompileRoute
import SelectTime

namespace Andreev.Bit

noncomputable def ForwardMatch.word {n : ℕ} (p : ForwardMatch n) :=
  List.ofFn (fun j => truthBit (p.link ((edgeOrder n).elem j).1 ((edgeOrder n).elem j).2))

theorem ForwardMatch.word_length {n : ℕ} (p : ForwardMatch n) :
    p.word.length = n * n := by
  rw [word, List.length_ofFn]
  rfl

#print axioms ForwardMatch.word_length

end Andreev.Bit
