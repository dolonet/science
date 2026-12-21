import PaperGraphInput
import WatchMenu

namespace Andreev.Bit.PaperGraph

open Andreev.Network Polynomial

namespace Request

variable {V E D : Type} {n m p : ℕ} [Fact p.Prime] {f : Polynomial (ZMod p)}
  [Fact (Irreducible f)]

/-- Transport the endpoints and anchor of any finite comparison graph
to vertex and edge numbers. The original tests can be supplied later. -/
def ofGraph (H : Graph V E D) (v : Fin n ≃ V) (e : Fin m ≃ E)
    (monic : f.Monic) (k : ℕ) : Request where
  n := n
  m := m
  src a := v.symm (H.src (e a))
  dst a := v.symm (H.dst (e a))
  anchor := e.symm H.anchor
  loopless a := fun h => H.loopless (e a) (v.symm.injective h)
  connected := by
    intro w
    have preserves (u w : V) (h : DG285.Sign.Adjacent H.src H.dst u w) :
        DG285.Sign.Adjacent (fun a => v.symm (H.src (e a)))
          (fun a => v.symm (H.dst (e a))) (v.symm u) (v.symm w) := by
      obtain ⟨a, h | h⟩ := h
      · exact ⟨e.symm a, Or.inl (by simp [h.1, h.2])⟩
      · exact ⟨e.symm a, Or.inr (by simp [h.1, h.2])⟩
    simpa only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] using
      (H.connected (v w)).lift v.symm preserves
  p := p
  f := f
  monic := monic
  k := k

variable (H : Graph V E D) (v : Fin n ≃ V) (e : Fin m ≃ E) (monic : f.Monic) (k : ℕ)

theorem number_hit (g : V → ZMod 3) (a : Fin m) :
    (ofGraph H v e monic k).graph.hit (g ∘ v) a = H.hit g (e a) := by
  simp [ofGraph, graph, Graph.hit]

theorem number_passing_iff (R : E → Bool → Prop) (g : V → ZMod 3) :
    Passing (ofGraph H v e monic k).graph (fun a => R (e a)) (g ∘ v) ↔ Passing H R g := by
  have every : (∀ a : Fin m, R (e a) (H.hit g (e a))) ↔ ∀ a : E, R a (H.hit g a) := by
    constructor
    · intro h a
      simpa only [Equiv.apply_symm_apply] using h (e.symm a)
    · exact fun h a => h (e a)
  simp only [Passing, number_hit]
  simp only [ofGraph, graph, Function.comp_apply, Equiv.apply_symm_apply, every]

/-- Every passing coloring and its edge outcomes survive the numbering,
including when the predicates reject both outcomes on an edge. -/
def numberColorings (R : E → Bool → Prop) :
    {g // Passing H R g} ≃ {g // Passing (ofGraph H v e monic k).graph (fun a => R (e a)) g} where
  toFun g := ⟨g.val ∘ v, (number_passing_iff H v e monic k R g.val).2 g.property⟩
  invFun u := ⟨u.val ∘ v.symm, (number_passing_iff H v e monic k R (u.val ∘ v.symm)).1 (by
    simpa only [Function.comp_def, Equiv.symm_apply_apply] using u.property)⟩
  left_inv g := by
    apply Subtype.ext
    funext w
    simp
  right_inv u := by
    apply Subtype.ext
    funext w
    simp

/-- Numbering both finite types preserves their cardinalities. -/
noncomputable def ofFiniteGraph [Fintype V] [Fintype E] : Request :=
  ofGraph H (Fintype.equivFin V).symm (Fintype.equivFin E).symm monic k

theorem ofFiniteGraph_size [Fintype V] [Fintype E] :
    (ofFiniteGraph H monic k).N = Fintype.card V + Fintype.card E := rfl

end Request

#print axioms Request.ofGraph
#print axioms Request.number_hit
#print axioms Request.numberColorings
#print axioms Request.ofFiniteGraph_size

end Andreev.Bit.PaperGraph
