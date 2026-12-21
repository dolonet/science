import TraceGraph
import RequireRows
import ScaleRows

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison Polynomial

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K L : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, DecidableEq (V i)] [∀ i, Field (L i)] {ι : ∀ i, K i →+* L i}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {w : ∀ i, Numbering (L i)}
  {d : ∀ i, Numbering (D i)} {z : ∀ i, Numbering (K i)}
  {H : ∀ i, Graph (V i) (E i) (D i)} {k m : I → ℕ}
  {p : ∀ i, PlacedGraph (H i) (K i) (k i)} {U Z : ∀ i, Finset (K i)}
  {a : ∀ i, TraceData (ι i) (fun u => (p i).addr u) (p i).atAnchor
    (p i).space (p i).pin (U i) (m i)}

theorem PlacementTime.traceTable (h : PlacementTime x v e z p)
    (graph : GraphTime x v e d H) (field : FieldTime x z) (large : FieldTime x w)
    (embed : MapTime x z w (fun i r => ι i r))
    (trace : TraceTime x z w (fun i => (p i).t) a)
    (rows : TestTime x z (fun i r => r ∈ U i)) (zeros : TestTime x z (fun i r => r ∈ Z i))
    (keep : ∀ i t, (p i).addr t ∈ U i) (disj : ∀ i, Disjoint (U i) (Z i))
    (cap : ∀ i, k i = (Z i).card + m i) :
    ∃ r : ∀ i, GraphTable (H i) (K i) (k i), GraphTableTime x v d z r := by
  choose r addresses cells read δ diff image using fun i =>
    (p i).fromTrace (a i) (keep i) (disj i) (cap i)
  have old := trace.cells field.size large embed h.addr (h.anchor graph)
  have base := trace.bits field.size large embed h.size h.addr
  have bits := field.scaledBits zeros h.size h.addr base
  have data := h.data graph
  refine ⟨r, ?_, ?_, ?_, ?_⟩
  · simp only [addresses, Function.Embedding.trans_apply]
    exact h.addr.comp data graph.inputs h.size field.size
  · simp only [cells, Set.mem_setOf_eq]
    exact (field.paddedRows rows zeros old).requireRows
      (read := fun i t u => (a i).read t (u / (rootProduct (Z i)).eval ((p i).addr t)))
      (test := fun i => (p i).copy.test) field.size h.size h.addr bits
      (h.tests graph)
  · simp only [read]
    refine TestTime.build _ (graph.inputs.prod field.size) ?_
    intro J B _ y s c env hc
    have sz := field.size.pull s env
    have row := (data.pull s env).apply (h.size.pull s env) (hc.fst sz)
    exact (bits.pull s env).apply (row.pair (hc.snd sz) sz)
  · intro J B _ y s f env colors
    have labels : MapTime y (fun j => (p (s j)).t) (fun _ => colorNum)
        (fun j => (δ (s j) (f j)).val) := by
      simp only [diff]
      exact (h.pull s env).differences (graph.pull s env) colors
    have val := trace.forward J s (fun j => δ (s j) (f j)) env labels
    exact (field.pull s env).scaledValues (zeros.pull s env) val
      (fun j => image (s j) (f j))

#print axioms PlacementTime.traceTable

end Andreev.Bit
