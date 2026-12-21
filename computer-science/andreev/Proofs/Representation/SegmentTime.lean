import GraphSegments

namespace Andreev.Bit

open Andreev.Word Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)]
  [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {z : ∀ i, Numbering (K i)} {c : ∀ i, K i} {B : I → ℕ}
  {S : ∀ i, Finset (Option (K i))}
  {r : ∀ i, Option (K i) → Option (K i) → Finset (Option (K i))}

theorem GraphTime.segments (h : GraphTime x v e d H) (field : FieldTime x z)
    (hc : ValueTime x z c) (hs : TestTime x (fun i => (z i).option) (fun i a => a ∈ S i))
    (hr : RouteTime x z r) (ht : ∀ i, Table (c i) (S i) (r i) (B i))
    (nz : ∀ i, c i ≠ 0) (pos : ∀ i, 1 ≤ B i)
    (nodes : ∀ i, Fintype.card (Node (V i) (E i)) ≤ Fintype.card (K i))
    (hq : ∀ i, (256 * (Fintype.card (Port (E i)) + 1) * B i)^2 ≤ Fintype.card (K i)) :
    ∃ (R : ∀ i, V i → Finset (Option (K i))) (M : ∀ i, E i → Finset (Option (K i))),
      TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ R i p.1) ∧
      TestTime x (fun i => (e i).prod (z i).option) (fun i p => p.2 ∈ M i p.1) ∧
      ∀ i, Segments (H i) LEnd (REnd (c i)) (R i) (M i) ∧ Covered (c i) (B i) (R i) (M i) := by
  obtain ⟨idx,hi⟩ := h.nodes.embed field.size nodes
  have ha := hi.comp h.startTime h.ports h.nodes field.size
  have hb := hi.comp h.finishTime h.ports h.nodes field.size
  obtain ⟨g,P,_,hp,ok⟩ := field.selectPaths hc hs hr ht nz pos h.ports ha hb
    (fun i j he => start_ne_finish (H i) j ((idx i).injective he)) hq
  choose R M valid using fun i =>
    pathSegments (H i) (idx i) (nz i) (g i) (P i) (ok i).1 (ok i).2
  obtain ⟨rt,mt⟩ := h.armSets field.size.option hp
    (fun i => (valid i).2.2.1) (fun i => (valid i).2.2.2)
  exact ⟨R,M,rt,mt,fun i => ⟨(valid i).1,(valid i).2.1⟩⟩

#print axioms GraphTime.segments

end Andreev.Bit
