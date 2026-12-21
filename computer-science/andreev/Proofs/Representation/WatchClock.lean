import WatchGraph

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D : I → Type} {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {H : ∀ i, Graph (V i) (E i) (D i)}
  [∀ i, DecidableEq (V i)]

/-- A pin comparison uses the other pin when its vertex equals the selected pin. -/
private theorem watchDst {a b : ∀ i, V i} (size : SizeTime x v)
    (ha : ValueTime x v a) (hb : ValueTime x v b) :
    MapTime x v v (fun i w => if w = a i then b i else w) := by
  refine MapTime.build _ size size ?_
  intro J B _ y s w env arg
  exact ValueTime.iteProp (arg.eq (ha.pull s env)) (hb.pull s env) arg

theorem GraphTime.watch (h : GraphTime x v e d H) :
    GraphTime x v (fun i => (Numbering.fin 1).sum (watchNum (v i) (e i)))
      (fun i => watchNum (v i) (e i)) (fun i => watchGraph (H i)) := by
  have one : SizeTime x (fun _ => Numbering.fin 1) := SizeTime.constFin 1
  have pins := h.verts.sum h.verts
  have watched := h.edges.sum pins
  have edges := one.sum watched
  have first := h.src.apply h.verts h.anchor
  have second := h.dst.apply h.verts h.anchor
  have anchor : ValueTime x (fun _ => Numbering.fin 1) (fun _ => 0) :=
    WordTime.fixed x (marks 0)
  refine ⟨h.verts, edges, watched, ?_, ?_, anchor.inl, ?_, ?_⟩
  · refine MapTime.sumDom one watched h.verts ?_ ?_
    · refine MapTime.build _ one h.verts ?_
      intro J B _ y s w env _
      exact first.pull s env
    · refine MapTime.sumDom h.edges pins h.verts h.src ?_
      refine MapTime.sumDom h.verts h.verts h.verts ?_ ?_
      · refine MapTime.build _ h.verts h.verts ?_
        intro J B _ y s w env _
        exact first.pull s env
      · refine MapTime.build _ h.verts h.verts ?_
        intro J B _ y s w env _
        exact second.pull s env
  · refine MapTime.sumDom one watched h.verts ?_ ?_
    · refine MapTime.build _ one h.verts ?_
      intro J B _ y s w env _
      exact second.pull s env
    · exact MapTime.sumDom h.edges pins h.verts h.dst
        (MapTime.sumDom h.verts h.verts h.verts
          (watchDst h.verts first second) (watchDst h.verts second first))
  · intro b
    refine TestTime.build _ edges ?_
    intro J B _ y s w _ _
    exact WordTime.fixed y [truthBit True]
  · refine MapTime.build _ watched edges ?_
    intro J B _ y s w env arg
    exact arg.inr (one.pull s env)

#print axioms Andreev.Bit.GraphTime.watch

end Andreev.Bit
