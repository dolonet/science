import FixedInputs
import GivenPower

namespace Andreev.Network

open Andreev.Bit DG285.Membership.FieldInput

theorem fixed_field {s n m k : ℕ} (hs : 2 ≤ s) (c : RawCircuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K] (p h : ℕ) [Fact p.Prime] (hh : 2 ≤ h)
    (card : Fintype.card K = p^h) (below : k < Fintype.card K)
    (room : (48504000000 : ℝ) * s * Real.logb 2 (Fintype.card K) ≤ fixedMargin p h k) :
    Nonempty (ReadableTable K k c.accepted) := by
  obtain ⟨f, hf, monic, height, eq, ⟨e⟩⟩ := given_power K p h (by omega) card
  obtain ⟨t⟩ := fixed_presented (k := k) f monic c hs hm (by rwa [eq])
    (by rwa [height]) (by rwa [eq, height])
  exact t.transport e

theorem fixed_common (u : UniversalFamily) (s : CircuitSize)
    (K : Type) [Field K] [Fintype K] (p h : ℕ) [Fact p.Prime] (hh : 2 ≤ h)
    (card : Fintype.card K = p^h) {k : ℕ} (below : k < Fintype.card K)
    (room : (u.constant : ℝ) * programScale s * Real.logb 2 (Fintype.card K) ≤
      fixedMargin p h k) :
    Nonempty (ReadableTable K k (u.circuit s).accepted) :=
  fixed_field (s.property.trans (u.lower s)) (u.circuit s) le_rfl K p h hh card below
    ((fixed_scale u s Fintype.one_lt_card).trans room)

#print axioms fixed_field
#print axioms fixed_common

end Andreev.Network
