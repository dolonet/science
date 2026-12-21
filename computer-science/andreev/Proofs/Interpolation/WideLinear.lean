import WideInput
import SmallGraph

namespace Andreev.Bit.WideInput

open Andreev.Network Andreev.Network.Native DG285.Membership.FieldInput Andreev.Trace

attribute [local instance] BuildInput.fieldFin BuildInput.fieldChar

theorem linear_built {I : Type*} (s : I → WideInput)
    (room : ∀ (i : I) (m : ℕ), 0 < m →
      1000 * m ≤ 12126000000 * ((s i).a.s + 1) * (s i).a.width →
      (200 : ℝ) * (↑(6*m : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card (AdjoinRoot (s i).a.f)) →
      6 * m ≤ (s i).a.k / 3 →
      let h := (s i).a.f.natDegree
      let p := (s i).a.p
      2 < h ∧ 7*m ≤ p^((h-1)/2) ∧ (p-1)*(7*m) ≤ (s i).cap+1 ∧
        h*((p-1)*(7*m)) + m + (s i).cap ≤ p^h) :
    Built s := by
  classical
  obtain ⟨p, placed, size⟩ := BuildInput.sizedPinnedPlacement
  let a (i : I) := (s i).a
  let g i := p (a i)
  let x (i : I) := (s i).word
  have input : WordTime x (fun i => wordPair (a i).word (marks (s i).cap)) :=
    WordTime.self x
  have env := input.left
  have time := placed.pull a env
  have field := BuildInput.field_time.pull a env
  have prime := BuildInput.prime_time.pull a env
  have card (i : I) : Fintype.card (AdjoinRoot (a i).f) = (a i).p ^ (a i).f.natDegree :=
    card_residue (a i).f (a i).monic
  have bounds (i : I) := room i _ (g i).pos (size (a i)) (g i).small (g i).limit
  letI : ∀ i, Nonempty (p (a i)).T := fun i =>
    Fintype.card_pos_iff.mp (p (a i)).pos
  have base : WordTime x (fun i => marks (a i).p) := prime.size
  obtain ⟨r, table⟩ := field.linearTable (p := fun i => (a i).p)
    prime base (env.trans (BuildInput.degreeTime.reindex a)) (field.primeEmbed base)
    (fun i => (a i).coords) (BuildInput.coordinateTime.pull a env)
    input.right time.size time.addr (fun i => (g i).addr.injective)
    (fun i => (g i).left) (fun i => (g i).right) time.left.coeff time.right.coeff
    card (fun i => (bounds i).1) (fun i => (bounds i).2.1) (fun i => (bounds i).2.2.1)
    (fun i => (bounds i).2.2.2.trans_eq (card i).symm)
  exact time.vectorTable (a := r) (BuildInput.graphTime.pull a env) field prime table

#print axioms Andreev.Bit.WideInput.linear_built

end Andreev.Bit.WideInput
