import GraphTime

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {W G D : I → Type} {w : ∀ i, Numbering (W i)} {g : ∀ i, Numbering (G i)}
  {d : ∀ i, Numbering (D i)} {N : ∀ i, Net (W i) (G i) (D i)}

private theorem fixedTest {V : I → Type} {e : ∀ i, Numbering (V i)} (sz : SizeTime x e)
    (p : Prop) : TestTime x e (fun _ _ => p) := by
  refine TestTime.build _ sz ?_
  intro J B _ y s v _env _arg
  exact WordTime.fixed y [truthBit p]

theorem NetTime.tests (h : NetTime x w g d N) (b : Bool) :
    TestTime x (fun i => edgeNum (w i) (g i) (d i)) (fun i z => (wiring (N i)).tests z b) := by
  have gateEdges := h.gates.prod (SizeTime.constFin 11)
  have readouts := h.inputs.sum gateEdges
  have wireTests := h.wires.sum readouts
  have domains := h.wires.sum wireTests
  refine TestTime.sumDom (SizeTime.constFin 3) domains ?_ ?_
  · exact fixedTest (SizeTime.constFin 3) (b = true)
  refine TestTime.sumDom h.wires wireTests ?_ ?_
  · exact fixedTest h.wires (b = true)
  refine TestTime.sumDom h.wires readouts (h.allowed b) ?_
  exact TestTime.sumDom h.inputs gateEdges
    (fixedTest h.inputs True) (fixedTest gateEdges (b = true))

theorem NetTime.anchor (_h : NetTime x w g d N) :
    ValueTime x (fun i => edgeNum (w i) (g i) (d i)) (fun i => (wiring (N i)).anchor) := by
  refine ValueTime.inl (e := fun _ => Numbering.fin 3)
    (v := fun _ => 0) ?_
  exact WordTime.fixed x (marks 0)

theorem NetTime.data (h : NetTime x w g d N) :
    MapTime x d (fun i => edgeNum (w i) (g i) (d i)) (fun i => (wiring (N i)).data) := by
  refine MapTime.build _ h.inputs h.edges ?_
  intro J B _ y s v env arg
  have hs := h.pull s env
  exact ValueTime.inr (SizeTime.constFin 3)
    (ValueTime.inr hs.wires
      (ValueTime.inr hs.wires
        (ValueTime.inl (f := fun j => (g (s j)).prod (Numbering.fin 11)) arg)))

#print axioms NetTime.tests
#print axioms NetTime.anchor
#print axioms NetTime.data

end Andreev.Bit
