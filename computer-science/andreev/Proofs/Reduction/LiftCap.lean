import AdvisedTable

namespace Andreev.Bit

open Andreev.Network

/-- Raising the degree limit changes neither the placement nor its cost. -/
def PlacedGraph.raiseCap {V E D K : Type} [Field K] [Fintype K]
    {H : Graph V E D} {m k : ℕ} (p : PlacedGraph H K m) (inc : m ≤ k) :
    PlacedGraph H K k :=
  { p with limit := p.limit.trans inc }

theorem PlacementTime.raiseCap {I : Type*} {A : Type} {x : I → List A}
    {V E D K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {H : ∀ i, Graph (V i) (E i) (D i)} {m k : I → ℕ}
    {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {z : ∀ i, Numbering (K i)}
    {p : ∀ i, PlacedGraph (H i) (K i) (m i)}
    (time : PlacementTime x v e z p) (inc : ∀ i, m i ≤ k i) :
    PlacementTime x v e z (fun i => (p i).raiseCap (inc i)) :=
  ⟨time.size, time.addr, time.left, time.right, time.place, time.owner⟩

#print axioms PlacedGraph.raiseCap
#print axioms PlacementTime.raiseCap

end Andreev.Bit
