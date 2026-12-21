import BuildLength
import BuildField

namespace Andreev.Bit

open DG285.Membership.FieldInput Polynomial

structure TraceInput where
  s : ℕ
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  m : ℕ
  card : Q f = 4 ^ m
  hs : 2 ≤ s
  size : s ≤ Q f
  below : k < Q f

attribute [instance] TraceInput.hp TraceInput.irr

noncomputable def TraceInput.word (i : TraceInput) :=
  wordPair (marks i.s)
    (wordPair (wordPair (marks i.p)
      (wordPair (marks i.f.natDegree) (numericTable (lowerArray i.f))))
      (wordPair (marks (Q i.f)) (marks i.k)))

noncomputable def TraceInput.number (i : TraceInput) : Numbering (AdjoinRoot i.f) :=
  Numbering.ofEquiv (index i.f i.monic)

theorem TraceInput.word_length (i : TraceInput) : i.word.length ≤ 10 * (Q i.f)^2 := by
  let q := Q i.f
  have hs : i.s ≤ q := i.size
  have hp : i.p ≤ q := Nat.le_self_pow i.irr.out.natDegree_pos.ne' _
  have hd : i.f.natDegree ≤ q := (Nat.lt_pow_self i.hp.out.one_lt i.f.natDegree).le
  have hk : i.k ≤ q := i.below.le
  have hq : q ≤ q*q := Nat.le_mul_of_pos_left _ (i.hp.out.pos.trans_le hp)
  have hdp := Nat.mul_le_mul hd hp
  simp only [TraceInput.word, wordPair_length, marks_length, numericTable_length]
  change i.s + ((i.p + (i.f.natDegree + i.f.natDegree*i.p)) + (q + i.k)) ≤ 10*q^2
  rw [pow_two]
  omega

theorem TraceInput.field_time : FieldTime TraceInput.word TraceInput.number := by
  have h := (WordTime.self TraceInput.word).right
  have hd := h.left
  exact extension_field_time (p := TraceInput.p) (f := TraceInput.f) TraceInput.monic
    hd.left hd.right.left hd.right.right h.right.left

#print axioms TraceInput.word_length
#print axioms TraceInput.field_time

end Andreev.Bit
