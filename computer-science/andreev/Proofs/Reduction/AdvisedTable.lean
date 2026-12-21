import RowAdvice
import ThinRows
import SparseSplit
import SparsePair

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K L : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, DecidableEq (V i)] [∀ i, Field (L i)] [∀ i, Fintype (L i)] {ι : ∀ i, K i →+* L i}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {w : ∀ i, Numbering (L i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)}

/-- The mask is chosen once for the graph. Every evaluation then uses the
same mask, including decoding without the input bits. -/
def AdvisedTable (x : I → List A) (v : ∀ i, Numbering (V i))
    (d : ∀ i, Numbering (D i)) (z : ∀ i, Numbering (K i))
    (H : ∀ i, Graph (V i) (E i) (D i)) (k : I → ℕ) : Prop :=
  ∃ (U : ∀ i, Finset (K i)) (r : ∀ i, GraphTable (H i) (K i) (k i)),
    GraphTableTime (fun i => withRows (x i) (z i) (U i)) v d z r

theorem PlacementTime.advisedSplit (h : PlacementTime x v e z p)
    (graph : GraphTime x v e d H) (field : FieldTime x z)
    (room : ∀ i, 64 * Fintype.card (p i).T * Nat.log 2 (Fintype.card (K i)) +
      k i ≤ Fintype.card (K i))
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 1) :
    AdvisedTable x v d z H k := by
  choose U test keep eq using fun i =>
    thin_rows (RingHom.id (K i)) (p i).addr (Nat.le_self_pow (by decide : 2 ≠ 0) _)
      (p i).pos (p i).limit (room i)
  obtain ⟨env, rows, zeros⟩ := withRows_time U field.size
  have ht := h.pull id env
  have gt := graph.pull id env
  have ft := field.pull id env
  obtain ⟨a, time⟩ := ht.thinSplitTrace gt ft test h₂ hq
  have ident : MapTime (fun i => withRows (x i) (z i) (U i)) z z
      (fun i r => RingHom.id (K i) r) := by
    refine MapTime.build _ ft.size ft.size ?_
    intro J B _ y s u _ hu
    exact hu
  exact ⟨U,ht.traceTable gt ft ft ident time rows zeros keep
    (fun _ => disjoint_compl_right) eq⟩

theorem PlacementTime.advisedPaired (h : PlacementTime x v e z p)
    (graph : GraphTime x v e d H) (field : FieldTime x z)
    (room : ∀ i, 64 * Fintype.card (p i).T * Nat.log 2 (Fintype.card (K i)) +
      k i ≤ Fintype.card (K i))
    (h₂ : ∀ i, (2 : K i) ≠ 0) (hq : ∀ i, Fintype.card (K i) % 3 = 2)
    (large : FieldTime x w) (embed : MapTime x z w (fun i r => ι i r))
    (hE : ∀ i, Fintype.card (L i) = Fintype.card (K i) ^ 2) :
    AdvisedTable x v d z H k := by
  choose U test keep eq using fun i =>
    thin_rows (ι i) (p i).addr (hE i).le (p i).pos (p i).limit (room i)
  obtain ⟨env, rows, zeros⟩ := withRows_time U field.size
  have ht := h.pull id env
  have gt := graph.pull id env
  have ft := field.pull id env
  have lt := large.pull id env
  have et := embed.pull id env
  obtain ⟨a, time⟩ := ht.thinPairedTrace gt ft test h₂ hq lt et hE
  exact ⟨U,ht.traceTable gt ft lt et time rows zeros keep
    (fun _ => disjoint_compl_right) eq⟩

#print axioms AdvisedTable
#print axioms PlacementTime.advisedSplit
#print axioms PlacementTime.advisedPaired

end Andreev.Bit
