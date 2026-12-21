import FlagReduction

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput Polynomial

/-- Promised instances of the prescribed field representation theorem.
The word supplies the circuit, size bound, field, order and degree cap. -/
structure BuildInput where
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
  room : (48504000000 : ℝ) * s * Real.logb 2 (Q f) ≤ min (k : ℝ) (Real.sqrt (Q f))
  upper : k ≤ Q f / 3

attribute [instance] BuildInput.hp BuildInput.irr

noncomputable def BuildInput.word (i : BuildInput) :=
  wordPair (circuitWord i.c) (wordPair (marks i.s)
    (wordPair (wordPair (marks i.p) (wordPair (marks i.f.natDegree) (numericTable (lowerArray i.f))))
      (wordPair (marks (Q i.f)) (marks i.k))))

abbrev BuildInput.Table (i : BuildInput) := ReadableTable (AdjoinRoot i.f) i.k i.c.accepted

theorem BuildInput.exists_table (i : BuildInput) : Nonempty i.Table := by
  letI := residueFintype i.f i.monic
  have hc := card_residue i.f i.monic
  exact prescribed_field i.hs i.c i.hm _ (by rw [hc]; exact i.room) (by rw [hc]; exact i.upper)

abbrev Construction := (i : BuildInput) → i.Table

def BuildInput.atOrder (i : BuildInput) (u : FieldScope) (k : ℕ → ℕ) : Prop :=
  i.k = k (Q i.f) ∧ (match u with
    | .all => True
    | .primes => i.f.natDegree = 1
    | .powers p => i.p = p)

/-- The two time hypotheses needed for the reductions. Construction
of the readout data is an additional goal of the representation theorem. -/
structure BuildTime (w : Construction) : Prop where
  cells : WordTime BuildInput.word (fun i => List.ofFn (entries (index i.f i.monic) (w i)))
  forward : WordTime
    (fun z : (i : BuildInput) × {b // i.c.accepted b} =>
      wordPair z.1.word (List.ofFn z.2.val))
    (fun z => bitTape (index z.1.f z.1.monic) (forwardPoly (w z.1) z.2))

#print axioms BuildInput.word
#print axioms BuildInput.exists_table
#print axioms BuildTime

end Andreev.Bit
