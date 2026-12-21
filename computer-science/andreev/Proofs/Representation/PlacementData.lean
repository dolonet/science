import RetainGraph
import TransportCopy
import FiniteAddr
import GraphBounds

namespace Andreev.Bit

open Andreev.Network Andreev.Comparison Andreev.CubicFiber

structure PlacedGraph {V E D : Type} (H : Graph V E D) (K : Type) [Field K] [Fintype K]
    (k : ℕ) where
  Y : Type
  Z : Type
  T : Type
  [yFin : Fintype Y]
  [zFin : Fintype Z]
  [tFin : Fintype T]
  y : Numbering Y
  z : Numbering Z
  t : Numbering T
  addr : T ↪ K
  left : SideData (I := Y) addr
  right : SideData (I := Z) addr
  copy : CopyMap H (tail left.i Z) (head Y right.i)
  pos : 0 < Fintype.card T
  degL : left.d = 3 * Fintype.card T
  degR : right.d = 3 * Fintype.card T
  limit : 6 * Fintype.card T ≤ k
  small : (200 : ℝ) * (↑(6 * Fintype.card T : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K)

attribute [instance] PlacedGraph.yFin PlacedGraph.zFin PlacedGraph.tFin

variable {I : Type*} {A : Type}
  {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}

structure SideTime {T Y : I → Type} [∀ i, Fintype (Y i)] {u : ∀ i, T i → K i}
    (x : I → List A) (z : ∀ i, Numbering (K i)) (t : ∀ i, Numbering (T i))
    (y : ∀ i, Numbering (Y i)) (p : ∀ i, SideData (I := Y i) (u i)) : Prop where
  size : SizeTime x y
  coeff : ValueTime x z (fun i => (p i).a)
  reps : MapTime x y z (fun i => (p i).x)
  proj : MapTime x t y (fun i => (p i).i)
  count : WordTime x (fun i => marks (p i).c)
  degree : WordTime x (fun i => marks (p i).d)

structure PlacementTime (x : I → List A) (v : ∀ i, Numbering (V i)) (e : ∀ i, Numbering (E i))
    (z : ∀ i, Numbering (K i)) (p : ∀ i, PlacedGraph (H i) (K i) (k i)) : Prop where
  size : SizeTime x (fun i => (p i).t)
  addr : MapTime x (fun i => (p i).t) z (fun i a => (p i).addr a)
  left : SideTime x z (fun i => (p i).t) (fun i => (p i).y) (fun i => (p i).left)
  right : SideTime x z (fun i => (p i).t) (fun i => (p i).z) (fun i => (p i).right)
  place : MapTime x e (fun i => (p i).t) (fun i a => (p i).copy.place a)
  owner : MapTime x (fun i => (p i).y.sum (p i).z) v (fun i => (p i).copy.owner)

#print axioms PlacedGraph
#print axioms SideTime
#print axioms PlacementTime

end Andreev.Bit
