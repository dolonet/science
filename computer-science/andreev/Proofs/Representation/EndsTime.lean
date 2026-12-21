import GraphTime

namespace Andreev.Bit

open Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {W G D : I → Type} {w : ∀ i, Numbering (W i)} {g : ∀ i, Numbering (G i)}
  {d : ∀ i, Numbering (D i)} {N : ∀ i, Net (W i) (G i) (D i)}

private theorem fixedFinTime {n : ℕ} (a : Fin n) :
    ValueTime x (fun _ => Numbering.fin n) (fun _ => a) :=
  WordTime.fixed x (marks a.val)

private theorem refTime (a : Fin 3) :
    ValueTime x (fun i => vertNum (w i) (g i)) (fun _ => Sum.inl a) :=
  (fixedFinTime a).inl

private theorem wireTime {v : ∀ i, W i} (hv : ValueTime x w v) :
    ValueTime x (fun i => vertNum (w i) (g i)) (fun i => Sum.inr (Sum.inl (v i))) :=
  ValueTime.inr (SizeTime.constFin 3) hv.inl

private theorem gateVertTime {v : ∀ i, G i} (hw : SizeTime x w) (hv : ValueTime x g v)
    (a : Fin 4) :
    ValueTime x (fun i => vertNum (w i) (g i)) (fun i => Sum.inr (Sum.inr (v i, a))) :=
  ValueTime.inr (SizeTime.constFin 3)
    (ValueTime.inr hw (hv.pair (fixedFinTime a) (SizeTime.constFin 4)))

/-- Branch on a finite input while retaining its equality with the selected slot. -/
private theorem finValueCases {n : ℕ} {V : I → Type} {v : ∀ i, Numbering (V i)}
    {a : I → Fin n} {f : ∀ i, Fin n → V i}
    (ha : ValueTime x (fun _ => Numbering.fin n) a)
    (branch : ∀ k, ValueTime (fun j : {i // a i = k} => x j.val)
      (fun j => v j.val) (fun j => f j.val k)) :
    ValueTime x v (fun i => f i (a i)) := by
  refine ha.toSymbol.finiteCases ?_
  intro k
  refine (branch k).congr (fun _ => rfl) ?_
  intro j
  exact congrArg (fun z => marks ((v j.val).rank (f j.val z)).val) j.property.symm

private def endpoint {W G D : Type} (target : Bool) (N : Net W G D)
    (e : Edges W G D) : Vert W G :=
  if target then (wiring N).dst e else (wiring N).src e

private theorem endpointsTime (h : NetTime x w g d N) (target : Bool) :
    MapTime x (fun i => edgeNum (w i) (g i) (d i)) (fun i => vertNum (w i) (g i))
      (fun i => endpoint target (N i)) := by
  have triangleSize : SizeTime x (fun _ => Numbering.fin 3) := SizeTime.constFin 3
  have slotSize : SizeTime x (fun _ => Numbering.fin 11) := SizeTime.constFin 11
  have gateEdges := h.gates.prod slotSize
  have inputAndGateEdges := h.inputs.sum gateEdges
  have testInputAndGateEdges := h.wires.sum inputAndGateEdges
  unfold edgeNum
  refine MapTime.sumDom triangleSize (h.wires.sum testInputAndGateEdges) h.verts ?_ ?_
  · refine MapTime.build _ triangleSize h.verts ?_
    intro J B _ y s u _env hu
    refine finValueCases
      (f := fun j k => endpoint target (N (s j)) (.inl k)) hu ?_
    intro k
    cases target <;> fin_cases k
    · exact refTime 0
    · exact refTime 0
    · exact refTime 1
    · exact refTime 1
    · exact refTime 2
    · exact refTime 2
  refine MapTime.sumDom h.wires testInputAndGateEdges h.verts ?_ ?_
  · refine MapTime.build _ h.wires h.verts ?_
    intro J B _ y s u _env hu
    cases target
    · exact refTime 2
    · exact wireTime hu
  refine MapTime.sumDom h.wires inputAndGateEdges h.verts ?_ ?_
  · refine MapTime.build _ h.wires h.verts ?_
    intro J B _ y s u _env hu
    cases target
    · exact refTime 0
    · exact wireTime hu
  refine MapTime.sumDom h.inputs gateEdges h.verts ?_ ?_
  · refine MapTime.build _ h.inputs h.verts ?_
    intro J B _ y s u env hu
    cases target
    · exact refTime 0
    · have h' := h.pull s env
      exact wireTime (h'.input.apply h'.wires hu)
  · refine MapTime.build _ gateEdges h.verts ?_
    intro J B _ y s u env hu
    have slots : SizeTime y (fun _ => Numbering.fin 11) := SizeTime.constFin 11
    have hg := hu.fst slots
    refine finValueCases
      (f := fun j k => endpoint target (N (s j)) (.inr (.inr (.inr (.inr ((u j).1, k))))))
      (hu.snd slots) ?_
    intro k
    let T := {j : J // (u j).2 = k}
    let t : T → J := Subtype.val
    have envT := WordTime.self (fun j : T => y (t j))
    have net := (h.pull s env).pull t envT
    have gate := hg.pull t envT
    have gateVert := gateVertTime net.wires gate
    have left := wireTime (g := fun j : T => g (s (t j))) (net.left.apply net.wires gate)
    have right := wireTime (g := fun j : T => g (s (t j))) (net.right.apply net.wires gate)
    have dest := wireTime (g := fun j : T => g (s (t j))) (net.dest.apply net.wires gate)
    cases target <;> fin_cases k
    · exact refTime 2
    · exact refTime 0
    · exact refTime 1
    · exact gateVert 2
    · exact gateVert 1
    · exact right
    · exact gateVert 0
    · exact gateVert 3
    · exact gateVert 1
    · exact gateVert 0
    · exact left
    · exact gateVert 0
    · exact gateVert 1
    · exact gateVert 2
    · exact right
    · exact gateVert 2
    · exact gateVert 1
    · exact gateVert 1
    · exact gateVert 0
    · exact gateVert 3
    · exact dest
    · exact gateVert 3

/-- Compute the source vertex address for every edge of the wiring graph. -/
theorem NetTime.src (h : NetTime x w g d N) :
    MapTime x (fun i => edgeNum (w i) (g i) (d i)) (fun i => vertNum (w i) (g i))
      (fun i => (wiring (N i)).src) :=
  endpointsTime h false

/-- Compute the destination vertex address for every edge of the wiring graph. -/
theorem NetTime.dst (h : NetTime x w g d N) :
    MapTime x (fun i => edgeNum (w i) (g i) (d i)) (fun i => vertNum (w i) (g i))
      (fun i => (wiring (N i)).dst) :=
  endpointsTime h true

#print axioms NetTime.src
#print axioms NetTime.dst

end Andreev.Bit
