import FieldRequest
import FamilyTime

namespace Andreev.Bit

open Andreev.Unroll DG285.Membership.FieldInput Polynomial

/-- A request for a universal circuit specified by its size and field. -/
structure FamilyRequest (u : UniversalFamily) where
  size : CircuitSize
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  below : k < Q f
  small : u.gates size ≤ Q f

attribute [instance] FamilyRequest.hp FamilyRequest.irr

namespace FamilyRequest

variable {u : UniversalFamily}

def setup (i : FamilyRequest u) : FieldRequest where
  n := programCount i.size + i.size.val
  m := u.gates i.size
  s := u.gates i.size
  c := u.circuit i.size
  hs := i.size.property.trans (u.lower i.size)
  hm := le_rfl
  p := i.p
  f := i.f
  monic := i.monic
  k := i.k
  small := i.small
  below := i.below

noncomputable def word (i : FamilyRequest u) :=
  wordPair (sizeWord i.size)
    (wordPair (wordPair (marks i.p) (wordPair (marks i.f.natDegree) (numericTable (lowerArray i.f))))
      (wordPair (marks (Q i.f)) (marks i.k)))

theorem setup_time (u : UniversalFamily) : WordTime (@word u) (fun i => i.setup.word) := by
  let size (i : FamilyRequest u) := i.size
  have source := WordTime.self (@word u)
  have sizeTime : WordTime (@word u) (fun i => sizeWord (size i)) := source.left
  exact (sizeTime.trans (u.build.reindex size)).pair
    ((sizeTime.trans (u.gateCount.reindex size)).pair source.right)

theorem length (i : FamilyRequest u) : i.word.length ≤ 21 * (Q i.f)^2 := by
  refine le_trans ?_ i.setup.word_length
  have sizeLe := u.lower i.size
  simp only [word, setup, FieldRequest.word, sizeWord, wordPair_length, marks_length]
  omega

end FamilyRequest

end Andreev.Bit

#print axioms Andreev.Bit.FamilyRequest.setup
#print axioms Andreev.Bit.FamilyRequest.setup_time
#print axioms Andreev.Bit.FamilyRequest.length
