import UniversalTable

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

abbrev SwitchWord := (i : SwitchInput) × (Fin i.b → Bool)

noncomputable def SwitchWord.word (z : SwitchWord) :=
  wordPair z.1.word (List.ofFn z.2)

noncomputable def SwitchWord.matrix (w : Construction) (z : SwitchWord) :=
  List.ofFn (entries (index z.1.f z.1.monic) ((w z.1.base).programmed z.2))

theorem SwitchWord.word_length (z : SwitchWord) : z.word.length ≤ 22 * (Q z.1.f)^2 := by
  have hw := z.1.word_length
  have hi := z.1.input_length
  have hp : Q z.1.f ≤ (Q z.1.f)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt z.1.base.below)
  simp only [word, wordPair_length, List.length_ofFn]
  omega

#print axioms SwitchWord.word
#print axioms SwitchWord.matrix
#print axioms SwitchWord.word_length

end Andreev.Bit
