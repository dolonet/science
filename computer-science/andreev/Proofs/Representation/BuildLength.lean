import GraphTable
import BuildSquare
import InverseMachine
import PaperRoom

namespace Andreev.Bit

open Andreev.Unroll Andreev.Routing DG285.Membership.FieldInput

private theorem BuildInput.base_le_order (i : BuildInput) : i.p ≤ Q i.f :=
  Nat.le_self_pow i.irr.out.natDegree_pos.ne' _

theorem BuildInput.size_le (i : BuildInput) : i.s ≤ Q i.f := by
  have hq : 2 ≤ Q i.f := i.hp.out.two_le.trans i.base_le_order
  have room : (4 * (12126000000 : ℕ) : ℝ) * i.s * Real.logb 2 (Q i.f) ≤
      min (i.k : ℝ) (Real.sqrt (Q i.f)) := by
    rw [show (4 * (12126000000 : ℕ) : ℝ) = 48504000000 by norm_num]
    exact i.room
  obtain ⟨hl, _, _, hk⟩ := explicit_paper_room 12126000000 i.hs hq room
  have hs : i.s + 1 ≤ 12126000000 * (i.s + 1) :=
    Nat.le_mul_of_pos_left _ (by decide)
  have ht := Nat.le_mul_of_pos_right (12126000000 * (i.s + 1)) hl
  have upper := i.upper
  exact (Nat.le_succ i.s).trans (hs.trans (ht.trans (hk.trans (by omega))))

theorem BuildInput.inputs_le (i : BuildInput) : i.n ≤ Q i.f := by
  have injective : Function.Injective i.c.input := by
    intro a b h
    have ha := i.c.input_node a
    rw [h, i.c.input_node b] at ha
    cases ha
    rfl
  have count : i.n ≤ i.m := by
    simpa using Fintype.card_le_of_injective i.c.input injective
  exact count.trans (i.hm.trans i.size_le)

/-- The circuit addresses and the lower coefficients are fixed-width tables. -/
theorem BuildInput.word_length (i : BuildInput) : i.word.length ≤ 20 * (Q i.f)^2 := by
  let q := Q i.f
  have hs : i.s ≤ q := i.size_le
  have hn : i.n ≤ q := i.inputs_le
  have hm : i.m ≤ q := i.hm.trans hs
  have hp : i.p ≤ q := i.base_le_order
  have hd : i.f.natDegree ≤ q := (Nat.lt_pow_self i.hp.out.one_lt i.f.natDegree).le
  have hk : i.k ≤ q := i.upper.trans (Nat.div_le_self _ _)
  have hq : q ≤ q*q := Nat.le_mul_of_pos_left _ (i.hp.out.pos.trans_le hp)
  have hmm := Nat.mul_le_mul hm hm
  have hnm := Nat.mul_le_mul hn hm
  have hdp := Nat.mul_le_mul hd hp
  simp only [BuildInput.word, circuitWord, wordPair_length, marks_length,
    List.length_ofFn, numericTable_length]
  change ((i.n + (i.m + i.c.output.val)) +
    (i.m + (i.m*i.m + (i.m*i.m + i.n*i.m)))) +
    (i.s + ((i.p + (i.f.natDegree + i.f.natDegree*i.p)) + (q + i.k))) ≤ 20*q^2
  rw [pow_two]
  omega

#print axioms BuildInput.size_le
#print axioms BuildInput.inputs_le
#print axioms BuildInput.word_length

end Andreev.Bit
