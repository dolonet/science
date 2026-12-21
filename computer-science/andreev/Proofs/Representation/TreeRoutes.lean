import TreePlacement

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (V i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {L : I → ℕ}

theorem GraphTime.routeForest (h : GraphTime x v e d H) (field : FieldTime x z)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2^L i)
    (hq : ∀ i, (1000000 * (Fintype.card (V i) + Fintype.card (E i) + 1) * L i)^2 ≤
      Fintype.card (K i)) :
    ∃ (c : ∀ i, K i) (U : ∀ i, V i → Finset (Option (K i))) (f : ∀ i, E i ↪ Option (K i)),
      ValueTime x z c ∧
      TestTime x (fun i => (v i).prod (z i).option) (fun i p => p.2 ∈ U i p.1) ∧
      MapTime x e (fun i => (z i).option) (fun i a => f i a) ∧
      TestTime x (fun i => (z i).option) (fun i a => a ∈ kept (U i) (f i)) ∧
      ∀ i, c i ≠ 0 ∧ c i ^ 6 ≠ 1 ∧ ForestPlacement (H i) (c i) (34 * L i + 1) (U i) (f i) := by
  have bound (i : I) := graph_bounds (V := V i) (E := E i) (hl i) (hq i) le_rfl
  obtain ⟨c,S,r,hc,hs,hr,table⟩ := field.routeTable len hl hlen (fun i => (bound i).2.1)
  have nz (i : I) := (table i).1
  obtain ⟨R,M,rt,mt,seg⟩ := h.segments field hc hs hr (fun i => (table i).2.2)
    nz (fun _ => Nat.le_add_left _ _) (fun i => (bound i).2.2.1) (fun i => (bound i).2.2.2.1)
  obtain ⟨U,f,hu,hf,kept,forest⟩ := h.trimForest field hc nz rt mt seg
  exact ⟨c,U,f,hc,hu,hf,kept,fun i => ⟨nz i,(table i).2.1,forest i⟩⟩

#print axioms GraphTime.routeForest

end Andreev.Bit
