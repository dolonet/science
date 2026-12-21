import HighInputs
import PointField

namespace Andreev.Network

open Andreev.Bit

theorem high_field {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K] (below : k < Fintype.card K)
    (room : (194016000000 : ℝ) * s * Real.logb 2 (Fintype.card K) ≤
      highMargin (Fintype.card K) k) :
    Nonempty (ReadableTable K k c.accepted) := by
  obtain ⟨p,hp,f,hf,monic,eq,⟨e⟩⟩ := present_field K
  obtain ⟨t⟩ := high_presented (k := k) f monic c hs hm (by rwa [eq]) (by rwa [eq])
  exact t.transport e

theorem high_common (u : UniversalFamily) (s : CircuitSize)
    (K : Type) [Field K] [Fintype K] {k : ℕ} (below : k < Fintype.card K)
    (room : 4 * (u.constant : ℝ) * programScale s * Real.logb 2 (Fintype.card K) ≤
      highMargin (Fintype.card K) k) :
    Nonempty (ReadableTable K k (u.circuit s).accepted) := by
  have hq : 2 ≤ Fintype.card K := Fintype.one_lt_card
  exact high_field (s.property.trans (u.lower s)) (u.circuit s) le_rfl K below
    ((high_family_scale u s hq).trans room)

end Andreev.Network

#print axioms Andreev.Network.high_field
#print axioms Andreev.Network.high_common
