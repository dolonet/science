import GenerateQueries
import ExecuteQueries

namespace Andreev.Bit

abbrev ReadInstance := (s : ReadSpec) × s.Fits

def readInput (t : ReadInstance) : List (ReadAlphabet ⊕ Bool) :=
  wordPair t.1.params (t.1.coefficients t.2)

/-- A single machine builds all instructions and reads the accepting input
from the operation tables, addresses, labels, sizes and coefficient bits. -/
theorem uniformReadout : WordTime readInput (fun t => t.1.answers t.2) := by
  let data (t : ReadInstance) := t.1.params
  let tape (t : ReadInstance) := t.1.coefficients t.2
  have ops := (WordTime.fst data tape).trans (generateQueries.reindex Sigma.fst)
  have bits := (((WordTime.snd data tape).trans (WordTime.reverse _)).trans
    (WordTime.map _ Glyph.bit)).trans (WordTime.suffix _ [.split])
  exact (bits.append ops).trans executeQueries

theorem readInput_length (t : ReadInstance) :
    (readInput t).length ≤ 12 * (t.1.q + 1)^3 := by
  obtain ⟨s,f⟩ := t
  have hn : s.n ≤ s.q := by
    simpa using Fintype.card_le_of_embedding (s.w.address.trans s.e.symm.toEmbedding)
  have hz := (s.e.symm 0).isLt
  have hk := s.lt
  simp only [readInput,wordPair_length,ReadSpec.params_length,ReadSpec.coefficients,bitTape_length]
  have h1 := Nat.mul_le_mul_right s.q hn
  have h2 := Nat.mul_le_mul_right s.q (show s.k + 1 ≤ s.q from hk)
  nlinarith [Nat.zero_le (s.q*s.q*s.q), Nat.zero_le (s.q*s.q)]

#print axioms uniformReadout
#print axioms readInput_length

end Andreev.Bit
