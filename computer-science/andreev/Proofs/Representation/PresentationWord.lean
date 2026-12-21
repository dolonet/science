import MonicInput
import PresentedRead

namespace Andreev.Bit

/-- Prime and digit count, lower coefficients of the monic modulus,
degree cap and number of bits, addresses and labels, coefficient tape. -/
noncomputable def presentationInput (t : PresentedInstance) :=
  let s := t.1
  let d := s.spec
  wordPair (wordPair (marks s.p) (wordPair (marks s.degree) (numericTable (lowerArray s.modulus))))
    (wordPair (wordPair (marks s.k) (marks s.n))
      (wordPair (wordPair (numericTable d.addr) (List.ofFn d.tags)) (d.coefficients t.2)))

theorem presentation_length (t : PresentedInstance) :
    (presentationInput t).length ≤ 10 * t.1.spec.q^2 := by
  obtain ⟨s,f⟩ := t
  let q := s.spec.q
  have hn : s.n ≤ q := by
    simpa using Fintype.card_le_of_embedding (s.w.address.trans s.spec.e.symm.toEmbedding)
  have hk : s.k + 1 ≤ q := s.lt
  have hd : s.degree ≤ q := s.degree_le
  have hp : s.p ≤ q := s.base_le
  have hnq := Nat.mul_le_mul_right q hn
  have hkq := Nat.mul_le_mul_right q hk
  have hdp := Nat.mul_le_mul hd hp
  have hq : q ≤ q*q := Nat.le_mul_of_pos_left _ (by omega)
  simp only [presentationInput,wordPair_length,marks_length,numericTable_length,
    List.length_ofFn,ReadSpec.coefficients,bitTape_length]
  change s.p + (s.degree + s.degree*s.p) +
      ((s.k + s.n) + ((s.n*q + s.n*q) + (s.k+1)*q)) ≤ 10*q^2
  rw [pow_two]
  omega

#print axioms presentationInput
#print axioms presentation_length

end Andreev.Bit
