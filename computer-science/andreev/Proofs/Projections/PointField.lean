import ReadableTransport
import PresentField
import PointSingle
import UniversalTable

namespace Andreev.Network

open Andreev.Bit

theorem point_field {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K] (below : k < Fintype.card K)
    (room : (48504000000 : ℝ) * s ≤ pointBound (Fintype.card K) k) :
    Nonempty (ReadableTable K k c.accepted) := by
  obtain ⟨p,hp,f,hf,monic,eq,⟨e⟩⟩ := present_field K
  obtain ⟨t⟩ := point_presented (k := k) f monic c hs hm (by rwa [eq]) (by rwa [eq])
  exact t.transport e

theorem point_common (u : UniversalFamily) (s : CircuitSize)
    (K : Type) [Field K] [Fintype K] {k : ℕ} (below : k < Fintype.card K)
    (room : (u.constant : ℝ) * (((s.val : ℝ) + 2) * Real.logb 2 ((s.val : ℝ) + 2)) ≤
      pointBound (Fintype.card K) k) :
    Nonempty (ReadableTable K k (u.circuit s).accepted) := by
  refine point_field (s.property.trans (u.lower s)) (u.circuit s) le_rfl K below ?_
  unfold UniversalFamily.constant at room
  push_cast at room
  exact (point_family u s).trans room

#print axioms point_field
#print axioms point_common

end Andreev.Network
