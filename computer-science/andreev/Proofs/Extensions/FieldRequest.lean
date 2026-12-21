import GridLength

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput Polynomial

structure FieldRequest where
  n : ℕ
  m : ℕ
  s : ℕ
  c : RawCircuit n m
  hs : 2 ≤ s
  hm : m ≤ s
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  small : s ≤ Q f
  below : k < Q f

attribute [instance] FieldRequest.hp FieldRequest.irr

namespace FieldRequest

noncomputable def word (i : FieldRequest) :=
  wordPair (circuitWord i.c) (wordPair (marks i.s)
    (wordPair (wordPair (marks i.p) (wordPair (marks i.f.natDegree) (numericTable (lowerArray i.f))))
      (wordPair (marks (Q i.f)) (marks i.k))))

abbrev Table (i : FieldRequest) := ReadableTable (AdjoinRoot i.f) i.k i.c.accepted

noncomputable def number (i : FieldRequest) : Numbering (AdjoinRoot i.f) :=
  Numbering.ofEquiv (index i.f i.monic)

noncomputable def fieldFin (i : FieldRequest) : Fintype (AdjoinRoot i.f) :=
  residueFintype i.f i.monic

theorem field_time : FieldTime word number := by
  have h := (WordTime.self word).right.right
  have hd := h.left
  exact extension_field_time (p := FieldRequest.p) (f := FieldRequest.f) FieldRequest.monic
    hd.left hd.right.left hd.right.right h.right.left

theorem inputs_le (i : FieldRequest) : i.n ≤ Q i.f := by
  have injective : Function.Injective i.c.input := by
    intro a b h
    have ha := i.c.input_node a
    rw [h, i.c.input_node b] at ha
    cases ha
    rfl
  have count : i.n ≤ i.m := by
    simpa using Fintype.card_le_of_injective i.c.input injective
  exact count.trans (i.hm.trans i.small)

theorem word_length (i : FieldRequest) : i.word.length ≤ 21 * (Q i.f)^2 := by
  let q := Q i.f
  have hs : i.s ≤ q := i.small
  have hn : i.n ≤ q := i.inputs_le
  have hm : i.m ≤ q := i.hm.trans hs
  have hp : i.p ≤ q := Nat.le_self_pow i.irr.out.natDegree_pos.ne' _
  have hd : i.f.natDegree ≤ q := (Nat.lt_pow_self i.hp.out.one_lt i.f.natDegree).le
  have hk : i.k ≤ q := i.below.le
  have hq : q ≤ q * q := Nat.le_mul_of_pos_left _ (i.hp.out.pos.trans_le hp)
  have hmm := Nat.mul_le_mul hm hm
  have hnm := Nat.mul_le_mul hn hm
  have hdp := Nat.mul_le_mul hd hp
  simp only [word, circuitWord, wordPair_length, marks_length,
    List.length_ofFn, numericTable_length]
  change ((i.n + (i.m + i.c.output.val)) +
    (i.m + (i.m * i.m + (i.m * i.m + i.n * i.m)))) +
    (i.s + ((i.p + (i.f.natDegree + i.f.natDegree * i.p)) + (q + i.k))) ≤ 21 * q^2
  rw [pow_two]
  omega

end FieldRequest

#print axioms FieldRequest.word
#print axioms FieldRequest.field_time
#print axioms FieldRequest.inputs_le
#print axioms FieldRequest.word_length

end Andreev.Bit
