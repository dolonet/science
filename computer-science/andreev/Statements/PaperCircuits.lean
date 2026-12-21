import PaperColoring

namespace Andreev.Paper

open Coloring Andreev.Network.Native

/-- Lemma 1. The machines in Cost use this graph and this equivalence.
The comparison bit is false at equal colors and true at unequal colors. -/
theorem lemma1 : Cost ∧ ∀ i : Instance,
    i.verts.size + i.edges.size ≤ 4040 * i.m ∧
    Function.Injective (graph i.c).data ∧
    (∀ a, (graph i.c).data a ≠ (graph i.c).anchor) ∧
    (∀ a b, (graph i.c).tests ((graph i.c).data a) b) ∧
    ∃ e : i.Passing ≃ i.Valid, e = graphEquiv i.c ∧
      ∀ (f : i.Passing) a, (graph i.c).hit f.val ((graph i.c).data a) = (e f).val a := by
  refine ⟨cost, fun i => ⟨i.linear, (graph i.c).data.injective, (graph i.c).away,
    (graph i.c).free, graphEquiv i.c, rfl, graph_read i.c⟩⟩

#print axioms lemma1

end Andreev.Paper
