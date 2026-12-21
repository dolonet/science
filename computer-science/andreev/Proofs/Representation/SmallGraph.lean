import VectorTimeGraph
import LinearBuild
import RepresentationOrder
import SmallRoom

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native DG285.Membership.FieldInput Andreev.Trace

attribute [local instance] BuildInput.fieldFin BuildInput.fieldChar

theorem BuildInput.smallGraph {I : Type*} (s : I → BuildInput)
    (small : ∀ i, (s i).p ≤ 3) : ConstructGraph s := by
  classical
  obtain ⟨p,placed⟩ := pinnedPlacement
  let g i := p (s i)
  let x (i : I) := (s i).word
  have env := WordTime.self x
  have time := placed.pull s env
  have field := field_time.pull s env
  have prime := prime_time.pull s env
  have card (i : I) : Fintype.card (AdjoinRoot (s i).f) = (s i).p ^ (s i).f.natDegree :=
    card_residue (s i).f (s i).monic
  have room (i : I) := small_room (h := (s i).f.natDegree)
    (k := (s i).k) (Fact.out : (s i).p.Prime).two_le (small i) (g i).pos
    (by rw [← card i]; exact (g i).small) (g i).limit
    (by rw [← card i]; exact (s i).upper_card)
  letI : ∀ i, Nonempty (p (s i)).T := fun i =>
    Fintype.card_pos_iff.mp (p (s i)).pos
  have base : WordTime x (fun i => marks (s i).p) := prime.size
  obtain ⟨a,table⟩ := field.linearTable (p := fun i => (s i).p)
    prime base (degreeTime.reindex s) (field.primeEmbed base)
    (fun i => (s i).coords) (coordinateTime.pull s env)
    (capTime.reindex s) time.size time.addr (fun i => (g i).addr.injective)
    (fun i => (g i).left) (fun i => (g i).right) time.left.coeff time.right.coeff
    card (fun i => (room i).1) (fun i => (room i).2.1) (fun i => (room i).2.2.1)
    (fun i => (room i).2.2.2.trans_eq (card i).symm)
  exact time.vectorTable (a := a) (graphTime.pull s env) field prime table

#print axioms BuildInput.smallGraph

end Andreev.Bit
