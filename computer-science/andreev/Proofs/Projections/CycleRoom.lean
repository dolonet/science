import PointField
import ListProjection
import HCChain

namespace Andreev.Network

open DG285.Grid DG29.NW

theorem cycle_room (R K : Type) [Field R] [Field K] [Fintype K] (i k : ℕ)
    (below : k < Fintype.card K)
    (room : (48504000000 : ℝ) * (512 * ((i : ℝ) + 1)^3) ≤
      Andreev.Bit.pointBound (Fintype.card K) k) :
    IsProjection (Andreev.Projection.nisanWigderson K R k) (HC R i) := by
  classical
  obtain ⟨m, c, hm, hc⟩ := verifier_size i
  have hs : 2 ≤ 512 * (i + 1)^3 := (DG285.Plane.size_ge_two c).trans hm
  obtain ⟨table⟩ := point_field hs (forgetColumn c) hm K below (by
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat] using room)
  let inputs := Equiv.subtypeEquivRight (forgetColumn_accepted c)
  let witness : CircuitListWitness K c k :=
    { marked := fun x y => table.matrix x y = true
      address := table.address
      lists := ⟨table.symbols, table.partition, table.disjoint⟩
      equiv := table.equiv.trans inputs
      reads := table.reads }
  exact projection_of_readable_representation c (0 : DG29.NW.Vert i) finProdFinEquiv hc
    (witness.toRepresentation c) rfl (fun _ _ => rfl)

end Andreev.Network

#print axioms Andreev.Network.cycle_room
