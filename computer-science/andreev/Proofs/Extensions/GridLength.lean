import GridInput

namespace Andreev.Bit

open DG285.Membership.FieldInput Andreev.Unroll

private theorem GridInput.size_le_subfield (i : GridInput) : i.s ≤ i.P := by
  have hs := i.hs
  have hP := i.big
  omega

private theorem GridInput.subfield_le_order (i : GridInput) : i.P ≤ Q i.f := by
  rw [i.card]
  exact Nat.le_self_pow (by
    have hr := i.hr
    omega) i.P

theorem GridInput.inputs_le (i : GridInput) : i.n ≤ Q i.f := by
  have injective : Function.Injective i.c.input := by
    intro a b h
    have ha := i.c.input_node a
    rw [h, i.c.input_node b] at ha
    cases ha
    rfl
  have count : i.n ≤ i.m := by
    simpa using Fintype.card_le_of_injective i.c.input injective
  exact count.trans (i.hm.trans (i.size_le_subfield.trans i.subfield_le_order))

/-- The extra subfield-size marker contributes at most one field order. -/
theorem GridInput.word_length (i : GridInput) : i.word.length ≤ 21 * (Q i.f)^2 := by
  let q := Q i.f
  have hP : i.P ≤ q := i.subfield_le_order
  have hs : i.s ≤ q := i.size_le_subfield.trans hP
  have hn : i.n ≤ q := i.inputs_le
  have hm : i.m ≤ q := i.hm.trans hs
  have hp : i.p ≤ q := Nat.le_self_pow i.irr.out.natDegree_pos.ne' _
  have hd : i.f.natDegree ≤ q := (Nat.lt_pow_self i.hp.out.one_lt i.f.natDegree).le
  have hk : i.k ≤ q := i.below.le
  have hq : q ≤ q * q := Nat.le_mul_of_pos_left _ (i.hp.out.pos.trans_le hp)
  have hmm := Nat.mul_le_mul hm hm
  have hnm := Nat.mul_le_mul hn hm
  have hdp := Nat.mul_le_mul hd hp
  simp only [GridInput.word, circuitWord, wordPair_length, marks_length,
    List.length_ofFn, numericTable_length]
  change ((i.n + (i.m + i.c.output.val)) +
    (i.m + (i.m * i.m + (i.m * i.m + i.n * i.m)))) +
    (i.s + ((i.p + (i.f.natDegree + i.f.natDegree * i.p)) + (q + (i.k + i.P)))) ≤ 21 * q^2
  rw [pow_two]
  omega

#print axioms GridInput.inputs_le
#print axioms GridInput.word_length

end Andreev.Bit
