import ComputeGraphTable
import SplitPlacement
import PairedPlacement

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K L : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, DecidableEq (V i)] [∀ i, Field (L i)] [∀ i, Fintype (L i)] {ι : ∀ i, K i →+* L i}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {w : ∀ i, Numbering (L i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)}

theorem PlacementTime.retain (h : PlacementTime x v e z p)
    (field : FieldTime x z) (cap : WordTime x (fun i => marks (k i)))
    (upper : ∀ i, k i ≤ Fintype.card (K i) / 3) :
    ∃ U Z : ∀ i, Finset (K i), TestTime x z (fun i a => a ∈ U i) ∧
      TestTime x z (fun i a => a ∈ Z i) ∧ (∀ i t, (p i).addr t ∈ U i) ∧
      (∀ i, Disjoint (U i) (Z i)) ∧
      (∀ i, k i = (Z i).card + 6 * Fintype.card (p i).T) ∧
      ∀ i, 2 * Fintype.card (K i) ≤ 3 * (U i).card :=
  field.retainedRows (D := fun i => 6 * Fintype.card (p i).T) h.size h.addr cap
    ((WordTime.fixed x (marks 6)).mul h.size.order) upper
    (fun i => Nat.mul_pos (by decide) (p i).pos)
    (fun i => (p i).limit) (fun _ => Nat.mul_le_mul_left 6 (Nat.sub_le _ _))

theorem PlacementTime.splitTable (h : PlacementTime x v e z p)
    (graph : GraphTime x v e d H) (field : FieldTime x z)
    (cap : WordTime x (fun i => marks (k i))) (upper : ∀ i, k i ≤ Fintype.card (K i) / 3)
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 1) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  obtain ⟨U, Z, rows, zeros, keep, disj, eq, size⟩ := h.retain field cap upper
  obtain ⟨a, time⟩ := h.splitTrace graph field size h₂ hq
  have ident : MapTime x z z (fun i r => RingHom.id (K i) r) := by
    refine MapTime.build _ field.size field.size ?_
    intro J B _ y s u _ hu
    exact hu
  exact h.traceTable graph field field ident time rows zeros keep disj eq

theorem PlacementTime.pairedTable (h : PlacementTime x v e z p)
    (graph : GraphTime x v e d H) (field : FieldTime x z)
    (cap : WordTime x (fun i => marks (k i))) (upper : ∀ i, k i ≤ Fintype.card (K i) / 3)
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 2)
    (large : FieldTime x w) (embed : MapTime x z w (fun i r => ι i r))
    (hE : ∀ i, Fintype.card (L i) = Fintype.card (K i) ^ 2) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  obtain ⟨U, Z, rows, zeros, keep, disj, eq, size⟩ := h.retain field cap upper
  obtain ⟨a, time⟩ := h.pairedTrace graph field size h₂ hq large embed hE
  exact h.traceTable graph field large embed time rows zeros keep disj eq

#print axioms PlacementTime.retain
#print axioms PlacementTime.splitTable
#print axioms PlacementTime.pairedTable

end Andreev.Bit
