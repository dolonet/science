import CircuitColor
import EndsTime
import WireTests

namespace Andreev.Bit

open Andreev.Network Andreev.Network.Native Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {W G D : I → Type} {w : ∀ i, Numbering (W i)} {g : ∀ i, Numbering (G i)}
  {d : ∀ i, Numbering (D i)} {N : ∀ i, Net (W i) (G i) (D i)}
  {n m : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

theorem NetTime.graphTime (h : NetTime x w g d N) :
    GraphTime x (fun i => vertNum (w i) (g i)) (fun i => edgeNum (w i) (g i) (d i))
      d (fun i => wiring (N i)) :=
  ⟨h.verts,h.edges,h.inputs,h.src,h.dst,h.anchor,h.tests,h.data⟩

def vertexNum (n m : ℕ) : Numbering (Vertices n m) :=
  vertNum (wireNum n m) (gateNum m)

def comparisonNum (n m : ℕ) : Numbering (Comparisons n m) :=
  edgeNum (wireNum n m) (gateNum m) (Numbering.fin n)

theorem WordTime.circuitGraph (h : WordTime x (fun i => circuitWord (C i))) :
    GraphTime x (fun i => vertexNum (n i) (m i)) (fun i => comparisonNum (n i) (m i))
      (fun i => Numbering.fin (n i)) (fun i => graph (C i)) :=
  h.compileNet.graphTime

variable {V E : I → Type} {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)}
  {H : ∀ i, Graph (V i) (E i) (D i)}

theorem GraphTime.pull {J : Type*} {B : Type} {y : J → List B} (h : GraphTime x v e d H)
    (s : J → I) (env : WordTime y (fun j => x (s j))) :
    GraphTime y (fun j => v (s j)) (fun j => e (s j)) (fun j => d (s j))
      (fun j => H (s j)) :=
  ⟨h.verts.pull s env,h.edges.pull s env,h.inputs.pull s env,h.src.pull s env,
    h.dst.pull s env,h.anchor.pull s env,fun b => (h.tests b).pull s env,h.data.pull s env⟩

#print axioms NetTime.graphTime
#print axioms vertexNum
#print axioms comparisonNum
#print axioms WordTime.circuitGraph
#print axioms GraphTime.pull

end Andreev.Bit
