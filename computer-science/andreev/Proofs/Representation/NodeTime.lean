import GraphTime
import Arms
import TimedRoutes

namespace Andreev.Bit

open Andreev.Network Andreev.Routing

def nodeNum {V E : Type} (v : Numbering V) (e : Numbering E) : Numbering (Node V E) :=
  v.sum (e.prod Numbering.bool)

def portNum {E : Type} (e : Numbering E) : Numbering (Port E) :=
  (e.prod Numbering.bool).sum e

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D : I → Type} {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {d : ∀ i, Numbering (D i)} {H : ∀ i, Graph (V i) (E i) (D i)}

private theorem fixedBoolSize : SizeTime x (fun _ => Numbering.bool) :=
  WordTime.fixed x (marks 2)

private theorem armSize (h : GraphTime x v e d H) :
    SizeTime x (fun i => (e i).prod Numbering.bool) :=
  h.edges.prod fixedBoolSize

theorem GraphTime.nodes (h : GraphTime x v e d H) :
    SizeTime x (fun i => nodeNum (v i) (e i)) :=
  h.verts.sum (armSize h)

theorem GraphTime.ports (h : GraphTime x v e d H) :
    SizeTime x (fun i => portNum (e i)) :=
  (armSize h).sum h.edges

theorem GraphTime.armVertexTime (h : GraphTime x v e d H) :
    MapTime x (fun i => (e i).prod Numbering.bool) v (fun i => armVertex (H i)) := by
  refine MapTime.build _ (armSize h) h.verts ?_
  intro J B _ y s k env arg
  have edge := arg.fst fixedBoolSize
  have side := (arg.snd fixedBoolSize).toSymbol
  have width := h.verts.pull s env
  exact ValueTime.cond side ((h.dst.pull s env).apply width edge)
    ((h.src.pull s env).apply width edge)

private theorem middleEndpointTime (h : GraphTime x v e d H) (side : Bool) :
    MapTime x e (fun i => nodeNum (v i) (e i)) (fun _ edge => .inr (edge, side)) := by
  refine MapTime.build _ h.edges h.nodes ?_
  intro J B _ y s edge env arg
  have bit : ValueTime y (fun _ => Numbering.bool) (fun _ => side) :=
    WordTime.fixed y (marks (Numbering.bool.rank side).val)
  exact ValueTime.inr (h.verts.pull s env) (arg.pair bit fixedBoolSize)

theorem GraphTime.startTime (h : GraphTime x v e d H) :
    MapTime x (fun i => portNum (e i)) (fun i => nodeNum (v i) (e i))
      (fun i => start (H i)) := by
  refine MapTime.sumDom (armSize h) h.edges h.nodes ?_ (middleEndpointTime h false)
  refine MapTime.build _ (armSize h) h.nodes ?_
  intro J B _ y s k env arg
  exact ValueTime.inl ((h.armVertexTime.pull s env).apply (h.verts.pull s env) arg)

theorem GraphTime.finishTime (h : GraphTime x v e d H) :
    MapTime x (fun i => portNum (e i)) (fun i => nodeNum (v i) (e i))
      (fun i => finish (H i)) := by
  refine MapTime.sumDom (armSize h) h.edges h.nodes ?_ (middleEndpointTime h true)
  refine MapTime.build _ (armSize h) h.nodes ?_
  intro J B _ y s k env arg
  exact ValueTime.inr (h.verts.pull s env) arg

#print axioms nodeNum
#print axioms portNum
#print axioms GraphTime.nodes
#print axioms GraphTime.ports
#print axioms GraphTime.armVertexTime
#print axioms GraphTime.startTime
#print axioms GraphTime.finishTime

end Andreev.Bit
