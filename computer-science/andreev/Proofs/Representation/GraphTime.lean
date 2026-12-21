import SumDomain
import Wiring

namespace Andreev.Bit

open Andreev.Network

def vertNum {W G : Type} (w : Numbering W) (g : Numbering G) : Numbering (Vert W G) :=
  (Numbering.fin 3).sum (w.sum (g.prod (Numbering.fin 4)))

def edgeNum {W G D : Type} (w : Numbering W) (g : Numbering G) (d : Numbering D) :
    Numbering (Edges W G D) :=
  (Numbering.fin 3).sum (w.sum (w.sum (d.sum (g.prod (Numbering.fin 11)))))

variable {I : Type*} {A : Type} {x : I → List A}
  {W G D V E : I → Type} {w : ∀ i, Numbering (W i)} {g : ∀ i, Numbering (G i)}
  {d : ∀ i, Numbering (D i)} {N : ∀ i, Net (W i) (G i) (D i)}

structure GraphTime (x : I → List A) (v : ∀ i, Numbering (V i)) (e : ∀ i, Numbering (E i))
    (d : ∀ i, Numbering (D i)) (H : ∀ i, Graph (V i) (E i) (D i)) : Prop where
  verts : SizeTime x v
  edges : SizeTime x e
  inputs : SizeTime x d
  src : MapTime x e v (fun i => (H i).src)
  dst : MapTime x e v (fun i => (H i).dst)
  anchor : ValueTime x e (fun i => (H i).anchor)
  tests : ∀ b, TestTime x e (fun i z => (H i).tests z b)
  data : MapTime x d e (fun i => (H i).data)

variable [Fintype A]

theorem SizeTime.constFin (m : ℕ) : SizeTime x (fun _ => Numbering.fin m) :=
  WordTime.fixed x (marks m)

theorem NetTime.pull {J : Type*} {B : Type} {y : J → List B} (h : NetTime x w g d N)
    (s : J → I) (env : WordTime y (fun j => x (s j))) :
    NetTime y (fun j => w (s j)) (fun j => g (s j)) (fun j => d (s j))
      (fun j => N (s j)) :=
  ⟨h.wires.pull s env,h.gates.pull s env,h.inputs.pull s env,h.left.pull s env,
    h.right.pull s env,h.dest.pull s env,fun b => (h.allowed b).pull s env,h.input.pull s env⟩

theorem NetTime.verts (h : NetTime x w g d N) :
    SizeTime x (fun i => vertNum (w i) (g i)) :=
  (SizeTime.constFin 3).sum (h.wires.sum (h.gates.prod (SizeTime.constFin 4)))

theorem NetTime.edges (h : NetTime x w g d N) :
    SizeTime x (fun i => edgeNum (w i) (g i) (d i)) :=
  (SizeTime.constFin 3).sum (h.wires.sum (h.wires.sum
    (h.inputs.sum (h.gates.prod (SizeTime.constFin 11)))))

#print axioms vertNum
#print axioms edgeNum
#print axioms GraphTime
#print axioms SizeTime.constFin
#print axioms NetTime.pull
#print axioms NetTime.verts
#print axioms NetTime.edges

end Andreev.Bit
