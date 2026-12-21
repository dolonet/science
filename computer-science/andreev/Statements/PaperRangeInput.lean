import HighTheorem
import FixedTheorem
import NonprimeTheorem

namespace Andreev.Paper

open Polynomial Andreev.Bit Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

/-- A polynomial-basis presentation, with a cap below its field order. -/
structure RangeField where
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  below : k < Q f

attribute [instance] RangeField.hp RangeField.irr

namespace RangeField

variable (i : RangeField)

abbrev q := Q i.f

abbrev h := i.f.natDegree

theorem order_ge_two : 2 ≤ i.q :=
  i.hp.out.two_le.trans (Nat.le_self_pow i.irr.out.natDegree_pos.ne' _)

noncomputable def word :=
  wordPair (wordPair (marks i.p) (wordPair (marks i.h) (numericTable (lowerArray i.f))))
    (wordPair (marks i.q) (marks i.k))

end RangeField

structure RangeCircuit extends RangeField where
  n : ℕ
  m : ℕ
  s : ℕ
  c : RawCircuit n m
  hs : 2 ≤ s
  hm : m ≤ s

namespace RangeCircuit

variable (i : RangeCircuit)

abbrev Table := ReadableTable (AdjoinRoot i.f) i.k i.c.accepted

noncomputable def word :=
  wordPair (circuitWord i.c) (wordPair (marks i.s) i.toRangeField.word)

noncomputable def scale : ℝ := ((i.s : ℝ) + 2) * Real.logb 2 i.q

def Room : Prop :=
  (48504000000 : ℝ) * i.s * Real.logb 2 i.q ≤ min (i.k : ℝ) (Real.sqrt i.q)

def wide (room : i.Room) : WideInput :=
  WideInput.ofCircuit i.f i.monic i.s i.k i.c i.hs i.hm i.below room

theorem wide_canonical (room : i.Room) : (i.wide room).Canonical := rfl

theorem wide_word (room : i.Room) : (i.wide room).raw = i.word := rfl

def request (small : i.s ≤ i.q) : FieldRequest :=
  { n := i.n, m := i.m, s := i.s, c := i.c, hs := i.hs, hm := i.hm,
    p := i.p, f := i.f, monic := i.monic, k := i.k, below := i.below, small := small }

theorem request_word (small : i.s ≤ i.q) : (i.request small).word = i.word := rfl

end RangeCircuit

structure RangeFamily extends RangeField where
  size : CircuitSize

namespace RangeFamily

variable (i : RangeFamily)

abbrev Table (u : UniversalFamily) :=
  ReadableTable (AdjoinRoot i.f) i.k (u.circuit i.size).accepted

noncomputable def word := wordPair (sizeWord i.size) i.toRangeField.word

noncomputable def scale : ℝ := programScale i.size * Real.logb 2 i.q

def Room (u : UniversalFamily) : Prop :=
  (48504000000 : ℝ) * u.gates i.size * Real.logb 2 i.q ≤ min (i.k : ℝ) (Real.sqrt i.q)

def wide (u : UniversalFamily) (room : i.Room u) : WideFamily u :=
  { size := i.size, p := i.p, f := i.f, monic := i.monic,
    k := i.k, below := i.below, room := room }

theorem wide_word (u : UniversalFamily) (room : i.Room u) : (i.wide u room).word = i.word := rfl

def request (u : UniversalFamily) (small : u.gates i.size ≤ i.q) : FamilyRequest u :=
  { size := i.size, p := i.p, f := i.f, monic := i.monic,
    k := i.k, below := i.below, small := small }

theorem request_word (u : UniversalFamily) (small : u.gates i.size ≤ i.q) :
    (i.request u small).word = i.word := rfl

end RangeFamily

/-- The uniform compiler produces the switch bits of the universal circuit. -/
def ProgramTime : Prop :=
  OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits)

/-- On a raw circuit word, time includes the table, both symbol lists and
the two coefficient-tape maps for the same table. -/
def WideCircuitRuns (condition : RangeCircuit → Prop) : Prop :=
  ∀ (I : Type) (a : I → RangeCircuit), (∀ i, condition (a i)) →
    ∃ (room : ∀ i, (a i).Room) (w : ∀ i, (a i).Table),
      WideInput.Cost (fun i => (a i).word) (fun i => (a i).wide (room i)) w

/-- The table is built before choosing program bits. Every program and
both witness maps use that same table. -/
def WideFamilyRuns (u : UniversalFamily) (condition : RangeFamily → Prop) : Prop :=
  ∀ (I : Type) (a : I → RangeFamily), (∀ i, condition (a i)) →
    ∃ (room : ∀ i, (a i).Room u) (w : ∀ i, (a i).Table u),
      WideFamily.Cost (fun i => (a i).word) (fun i => (a i).wide u (room i)) w

#print axioms RangeCircuit.wide_canonical
#print axioms RangeCircuit.request_word
#print axioms RangeFamily.wide_word
#print axioms WideCircuitRuns

end Andreev.Paper
