import VectorGraph
import SmallRoom
import LinearTable
import FieldPlacement

namespace Andreev.Network

open Andreev.Trace Andreev.Routing

/-- Two coordinates suffice for both small characteristics. Extra edges test
membership in the same three-element palette even when the ambient space is larger. -/
theorem small_graph {V E : Type} [Fintype V] [Fintype E] {n : ℕ} (H : Graph V E (Fin n))
    (K : Type) [Field K] [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p] (hp : p ≤ 3)
    (hcard : Fintype.card K = p^h)
    {k L : ℕ} (hl : 1 ≤ L) (hlen : Fintype.card K ≤ 2^L)
    (hq : (6000000 * (Fintype.card V + Fintype.card E + 1) * L)^2 ≤ Fintype.card K)
    (hk : 6000000 * (Fintype.card V + Fintype.card E + 1) * L ≤ k)
    (hu : k ≤ Fintype.card K / 3) : Represented H K k := by
  classical
  have hedge := pin_edges_card_le H
  let size := Fintype.card V + Fintype.card (Andreev.Trace.Edges H) + 1
  have budget : 3 * (1000000 * size * L) ≤
      6000000 * (Fintype.card V + Fintype.card E + 1) * L := by
    rw [← Nat.mul_assoc 3]
    exact Nat.mul_le_mul_right _ (by dsimp [size]; omega)
  have cut : 1000000 * size * L ≤ k/3 := by omega
  have sq : (1000000 * size * L)^2 ≤ Fintype.card K :=
    (Nat.pow_le_pow_left ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans budget) 2).trans hq
  obtain ⟨_,I,J,T,fI,fJ,fT,x,l,r,M,hm,_,hd,hs⟩ :=
    field_placement (pinGraph H) K hl hlen sq cut
  letI : Nonempty T := Fintype.card_pos_iff.mp hm
  have hp2 := (Fact.out : p.Prime).two_le
  rw [hcard] at hs hu
  obtain ⟨hh,hc,hfit,room⟩ := small_room hp2 hp hm hs hd hu
  have dimension := (label_dim (ZMod p) (by decide : 0 < 2) l.i r.i).2
  rw [← hcard] at room
  obtain ⟨S,read,e,hr⟩ := linear_table x x.injective l r hcard (by decide : 0 < 2) hh
    (by omega) hc hfit room
  have hy : 3 ≤ Fintype.card (Fin 2 → ZMod p) := by
    rw [Fintype.card_fun, Fintype.card_fin, ZMod.card]
    exact (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_left hp2 2)
  obtain ⟨enc⟩ := nonempty_color_embedding _ hy
  exact vector_graph (ZMod p) enc M x x.injective S read e hr

#print axioms small_graph

end Andreev.Network
