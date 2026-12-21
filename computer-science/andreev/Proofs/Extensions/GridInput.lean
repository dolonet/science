import BuildLength
import BuildField
import OrderBound
import GridOutput
import TableEntries
import GridPadTime
import BuildGrid

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput Polynomial

structure GridInput where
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
  P : ℕ
  r : ℕ
  power : IsPrimePow P
  hr : 2 ≤ r
  card : Q f = P ^ (2*r)
  big : 8*(s-1) < P
  low : P*(s-1) ≤ k
  gap : 2*s*P-s^2+1 ≤ Q f-k

attribute [instance] GridInput.hp GridInput.irr

namespace GridInput

noncomputable def word (i : GridInput) :=
  wordPair (circuitWord i.c) (wordPair (marks i.s)
    (wordPair (wordPair (marks i.p) (wordPair (marks i.f.natDegree) (numericTable (lowerArray i.f))))
      (wordPair (marks (Q i.f)) (wordPair (marks i.k) (marks i.P)))))

noncomputable def number (i : GridInput) : Numbering (AdjoinRoot i.f) :=
  Numbering.ofEquiv (index i.f i.monic)

noncomputable def fieldFin (i : GridInput) : Fintype (AdjoinRoot i.f) :=
  residueFintype i.f i.monic

abbrev Table (i : GridInput) := ReadableTable (AdjoinRoot i.f) i.k i.c.accepted

def padded (i : GridInput) : DG285.Grid.Circuit i.n i.s :=
  Andreev.Lines.gridPad i.c i.hs i.hm

theorem below (i : GridInput) : i.k < Q i.f := by
  have := i.gap
  omega

theorem field_time : FieldTime word number := by
  have h := (WordTime.self word).right.right
  have hd := h.left
  exact extension_field_time (p := GridInput.p) (f := GridInput.f) GridInput.monic
    hd.left hd.right.left hd.right.right h.right.left

theorem gates : GridCircuitTime word padded := by
  have h := WordTime.self word
  exact ⟨grid_pad_time (c := GridInput.c) h.left h.right.left GridInput.hs GridInput.hm,
    grid_column_time (a := GridInput.c) h.left GridInput.hs GridInput.hm⟩

end GridInput

#print axioms GridInput.word
#print axioms GridInput.below
#print axioms GridInput.field_time
#print axioms GridInput.gates

end Andreev.Bit
