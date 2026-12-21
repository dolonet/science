import TableCompleteness

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial

/-- A circuit in which the first b input positions are reserved for a program.
No program is supplied to the table builder. -/
structure SwitchInput where
  b : ℕ
  s : ℕ
  m : ℕ
  t : ℕ
  c : RawCircuit (b + s) m
  ht : 2 ≤ t
  hm : m ≤ t
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  room : (48504000000 : ℝ) * t * Real.logb 2 (Q f) ≤ min (k : ℝ) (Real.sqrt (Q f))
  upper : k ≤ Q f / 3

attribute [instance] SwitchInput.hp SwitchInput.irr

def SwitchInput.base (i : SwitchInput) : BuildInput :=
  ⟨i.b + i.s, i.m, i.t, i.c, i.ht, i.hm, i.p, i.f, i.monic, i.k, i.room, i.upper⟩

noncomputable def SwitchInput.word (i : SwitchInput) :=
  wordPair i.base.word (wordPair (marks i.b) (marks i.s))

theorem SwitchInput.input_length (i : SwitchInput) : i.b + i.s ≤ Q i.f :=
  i.base.inputs_le

theorem SwitchInput.word_length (i : SwitchInput) : i.word.length ≤ 21 * (Q i.f)^2 := by
  have hw : i.base.word.length ≤ 20 * (Q i.f)^2 := i.base.word_length
  have hi := i.input_length
  have hp : Q i.f ≤ (Q i.f)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt i.base.below)
  simp only [word, wordPair_length, marks_length]
  omega

abbrev SwitchAccept :=
  (i : SwitchInput) × (u : Fin i.b → Bool) × {v : Fin i.s → Bool // i.c.accepted (Fin.append u v)}

noncomputable def SwitchAccept.word (z : SwitchAccept) :=
  wordPair z.1.word (wordPair (List.ofFn z.2.1) (List.ofFn z.2.2.val))

theorem SwitchAccept.word_length (z : SwitchAccept) : z.word.length ≤ 22 * (Q z.1.f)^2 := by
  have hw := z.1.word_length
  have hi := z.1.input_length
  have hp : Q z.1.f ≤ (Q z.1.f)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt z.1.base.below)
  simp only [word, wordPair_length, List.length_ofFn]
  omega

#print axioms SwitchInput.word
#print axioms SwitchInput.input_length
#print axioms SwitchInput.word_length
#print axioms SwitchAccept.word_length

end Andreev.Bit
