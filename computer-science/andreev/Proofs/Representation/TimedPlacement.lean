import PlaceSides

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, Fintype (V i)] [∀ i, Fintype (E i)] [∀ i, Fintype (K i)]
  [∀ i, Field (K i)] [∀ i, DecidableEq (K i)]
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  {L k : I → ℕ}

/-- The field placement with uniform polynomial time bounds on every data component.
Only the graph, field arithmetic and width are used as computational inputs. -/
theorem GraphTime.placement (h : GraphTime x v e d H) (field : FieldTime x z)
    (len : WordTime x (fun i => marks (L i))) (hl : ∀ i, 1 ≤ L i)
    (hlen : ∀ i, Fintype.card (K i) ≤ 2^L i)
    (hq : ∀ i, (1000000 * (Fintype.card (V i) + Fintype.card (E i) + 1) * L i)^2 ≤
      Fintype.card (K i))
    (hk : ∀ i, 1000000 * (Fintype.card (V i) + Fintype.card (E i) + 1) * L i ≤ k i) :
    (∀ i, 5 ≤ Fintype.card (K i)) ∧
    ∃ g : ∀ i, PlacedGraph (H i) (K i) (k i), PlacementTime x v e z g ∧
      ∀ i, Fintype.card (g i).T ≤ Fintype.card (Port (E i)) * (2 * (34 * L i + 1)) := by
  classical
  have bound (i : I) := graph_bounds (V := V i) (E := E i) (hl i) (hq i) (hk i)
  refine ⟨fun i => (bound i).1,?_⟩
  obtain ⟨c,S,r,hc,hs,hr,table⟩ := field.routeTable len hl hlen (fun i => (bound i).2.1)
  have nz (i : I) := (table i).1
  obtain ⟨R,M,rt,mt,seg⟩ := h.segments field hc hs hr (fun i => (table i).2.2)
    nz (fun _ => Nat.le_add_left _ _) (fun i => (bound i).2.2.1) (fun i => (bound i).2.2.2.1)
  obtain ⟨p,hp⟩ := h.retain field hc nz rt mt seg
  exact hp.placed field hc nz (fun i => (bound i).2.2.2.2 _ (p i).bound)

#print axioms GraphTime.placement

end Andreev.Bit
