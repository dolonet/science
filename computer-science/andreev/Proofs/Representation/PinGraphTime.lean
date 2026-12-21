import TimedPlacement
import Pins
import FilterTime

namespace Andreev.Bit

open Andreev.Network

/-- Order the original edges first, then the added edges in vertex order. -/
noncomputable def pinNum {V E D : Type} (v : Numbering V) (e : Numbering E)
    (H : Graph V E D) : Numbering (Andreev.Trace.Edges H) :=
  e.sum (v.subtype (fun w => H.src H.anchor ≠ w))

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D : I → Type} {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {H : ∀ i, Graph (V i) (E i) (D i)}

/-- Adding one pin edge for each vertex other than the first pin preserves the graph's
uniform polynomial-time representation. -/
theorem GraphTime.pins (h : GraphTime x v e d H) :
    GraphTime x v (fun i => pinNum (v i) (e i) (H i)) d
      (fun i => Andreev.Trace.pinGraph (H i)) := by
  let P (i : I) (w : V i) := (H i).src (H i).anchor ≠ w
  let extra (i : I) := (v i).subtype (P i)
  have pin := h.src.apply h.verts h.anchor
  have keep : TestTime x v P := by
    refine TestTime.build P h.verts ?_
    intro J B _ y s w env arg
    exact ((pin.pull s env).eq arg).truthNot
  have extraSize : SizeTime x extra := keep.sizeSubtype h.verts
  have edgeSize : SizeTime x (fun i => (e i).sum (extra i)) := h.edges.sum extraSize
  change GraphTime x v (fun i => (e i).sum (extra i)) d _
  refine ⟨h.verts, edgeSize, h.inputs, ?_, ?_, h.anchor.inl, ?_, ?_⟩
  · refine MapTime.sumDom h.edges extraSize h.verts h.src ?_
    refine MapTime.build _ extraSize h.verts ?_
    intro J B _ y s w env _
    exact pin.pull s env
  · refine MapTime.sumDom h.edges extraSize h.verts h.dst ?_
    refine MapTime.build _ extraSize h.verts ?_
    intro J B _ y s w env arg
    exact (keep.pull s env).subtypeVal (h.verts.pull s env) arg
  · intro b
    refine TestTime.sumDom h.edges extraSize (h.tests b) ?_
    refine TestTime.build _ extraSize ?_
    intro J B _ y s w _env _arg
    exact WordTime.fixed y [truthBit True]
  · refine MapTime.build _ h.inputs edgeSize ?_
    intro J B _ y s w env arg
    exact ((h.data.pull s env).apply (h.edges.pull s env) arg).inl

#print axioms pinNum
#print axioms GraphTime.pins

end Andreev.Bit
