import FieldPlacement
import ExtensionTable

namespace Andreev.Network

open Andreev.Routing Andreev.Comparison DG285.Grid DG29.NW

/-- Comparison graphs over any finite field of characteristic at least five. -/
theorem field_graph {V E : Type} [Fintype V] [Fintype E] {n : ℕ} (H : Graph V E (Fin n))
    (K : Type) [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp : 5 ≤ p)
    {k L : ℕ} (hl : 1 ≤ L) (hlen : Fintype.card K ≤ 2^L)
    (hq : (1000000 * (Fintype.card V + Fintype.card E + 1) * L)^2 ≤ Fintype.card K)
    (hk : 1000000 * (Fintype.card V + Fintype.card E + 1) * L ≤ k)
    (hu : k ≤ Fintype.card K / 3) : Represented H K k := by
  obtain ⟨_,Y,Z,T,fY,fZ,fT,x,left,right,M,hpos,_,hd,hs⟩ :=
    field_placement H K hl hlen hq hk
  obtain ⟨h₂,h₃⟩ := field_orbit_lists_char_ge_five K p hp
  exact represented_of_lists M fun a b hab =>
    field_orbit_lists x.injective _ left right M.connected h₂ h₃ a b hab
      k (6 * Fintype.card T) hu (by omega) hd (by omega) hs

theorem field_witness {n s : ℕ} (c : Circuit n s) (K : Type) [Field K] [Fintype K]
    {p : ℕ} [Fact p.Prime] [CharP K p] (hp : 5 ≤ p)
    {k L : ℕ} (hl : 1 ≤ L) (hlen : Fintype.card K ≤ 2^L)
    (hq : (2021000000 * (s + 1) * L)^2 ≤ Fintype.card K)
    (hk : 2021000000 * (s + 1) * L ≤ k)
    (hu : k ≤ Fintype.card K / 3) :
    Nonempty (CircuitListWitness K c k) := by
  obtain ⟨V,E,v,e,H,size,models⟩ := circuit_graph c
  have bound : 1000000 * (Fintype.card V + Fintype.card E + 1) * L ≤
      2021000000 * (s+1) * L := Nat.mul_le_mul_right _ (by omega)
  exact witness_of_graph H c models (field_graph H K hp hl hlen
    ((Nat.pow_le_pow_left bound 2).trans hq) (bound.trans hk) hu)

#print axioms field_graph
#print axioms field_witness

end Andreev.Network
