import AdvisedCases
import SizedPlacement
import LiftCap
import RepresentationOrder

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

/-- The initial limit governs the placement. The final limit governs
the degree of the fitting polynomials and the coefficient tape. -/
structure WideInput where
  a : BuildInput
  cap : ℕ
  inc : a.k ≤ cap
  below : cap < Q a.f

namespace WideInput

noncomputable def word (i : WideInput) := wordPair i.a.word (marks i.cap)

abbrev Table (i : WideInput) := ReadableTable (AdjoinRoot i.a.f) i.cap i.a.c.accepted

abbrev GraphRep (i : WideInput) := GraphTable (graph i.a.c) (AdjoinRoot i.a.f) i.cap

noncomputable def supplied (i : WideInput) (U : Finset (AdjoinRoot i.a.f)) :=
  withRows i.word i.a.number U

def Gap (i : WideInput) : Prop :=
  12126000000 * (i.a.s+1) * i.a.width * Nat.log 2 (Q i.a.f) + i.cap ≤ Q i.a.f

def Point (i : WideInput) : Prop :=
  (48504000000 : ℝ) * i.a.s * Real.logb 2 (Q i.a.f) * Real.logb 2 (Q i.a.f) ≤
    (Q i.a.f : ℝ) - i.cap

def Advised {I : Type*} (s : I → WideInput) : Prop :=
  AdvisedTable (fun i => (s i).word)
    (fun i => vertexNum (s i).a.n (s i).a.m) (fun i => Numbering.fin (s i).a.n)
    (fun i => (s i).a.number) (fun i => graph (s i).a.c) (fun i => (s i).cap)

def Built {I : Type*} (s : I → WideInput) : Prop :=
  ∃ r : ∀ i, (s i).GraphRep,
    GraphTableTime (fun i => (s i).word) (fun i => vertexNum (s i).a.n (s i).a.m)
      (fun i => Numbering.fin (s i).a.n) (fun i => (s i).a.number) r

theorem word_length (i : WideInput) : i.word.length ≤ 21 * (Q i.a.f)^2 := by
  rw [word, wordPair_length, marks_length]
  have h := i.a.word_length
  have hc := i.below
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (Q i.a.f)
  omega

theorem supplied_length (i : WideInput) (U : Finset (AdjoinRoot i.a.f)) :
    (i.supplied U).length ≤ 22 * (Q i.a.f)^2 := by
  rw [supplied, withRows_length, card_residue]
  change i.word.length + Q i.a.f ≤ 22 * (Q i.a.f)^2
  have := Nat.le_self_pow (by decide : 2 ≠ 0) (Q i.a.f)
  have := i.word_length
  omega

theorem Gap.room {i : WideInput} (h : i.Gap) {n : ℕ}
    (size : 1000 * n ≤ 12126000000 * (i.a.s+1) * i.a.width) :
    64 * n * Nat.log 2 (Fintype.card (AdjoinRoot i.a.f)) + i.cap ≤
      Fintype.card (AdjoinRoot i.a.f) := by
  rw [card_residue]
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _
    ((Nat.mul_le_mul_right n (by decide : 64 ≤ 1000)).trans size)) _).trans h

end WideInput

#print axioms WideInput.Advised
#print axioms WideInput.Built
#print axioms WideInput.word_length
#print axioms WideInput.supplied_length
#print axioms WideInput.Gap.room

end Andreev.Bit
