import TraceProgramOrder
import TraceForward
import TraceBackward
import TraceOutput

namespace Andreev.Bit

open DG29.TraceControls Andreev.Unroll Andreev.Projection

universe u

variable {I : Type u} {A : Type} {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {s cap b : I → ℕ} {U : ∀ i, (Fin (b i) → Bit) → (Fin (s i) → Bool) → Prop}

/-- Uniform machines with time measured directly in the field order. -/
structure TraceCost (x : I → List A) (k : ∀ i, Numbering (K i)) (num : Numbering Bit)
    (r : ∀ i, TraceSolution (K i) (s i) (cap i)) : Prop where
  build : OrderTime (fun i => (k i).size) x
    (fun i => traceOutput (k i) (r i).index num (r i).table)
  program : OrderTime (fun z : (i : I) × TraceSource (s i) => (k z.1).size)
      (fun z => wordPair (x z.1) (circuitWord z.2.C))
      (fun z => switchWord (r z.1).index ((r z.1).compile z.2.C z.2.fit))
  forward : OrderTime (fun z : (i : I) × (p : (r i).W → Bit) × {v // (r i).accepts p v} =>
      (k z.1).size)
      (fun z => wordPair (x z.1) (wordPair (switchWord (r z.1).index z.2.1)
        (List.ofFn z.2.2.val)))
      (fun z => bitTape (k z.1).elem ((((r z.1).table.equiv z.2.1).symm z.2.2).val))
  inverse : OrderTime (fun z : (i : I) × (p : (r i).W → Bit) × (r i).Fit p => (k z.1).size)
      (fun z => wordPair (x z.1) (bitTape (k z.1).elem z.2.2.val))
      (fun z => List.ofFn ((r z.1).table.equiv z.2.1 z.2.2).val)

structure DirectCost (x : I → List A) (k : ∀ i, Numbering (K i)) (num : Numbering Bit)
    (t : ∀ i, TraceTable (K i) (Fin (b i)) (s i) (cap i) (U i)) : Prop where
  build : OrderTime (fun i => (k i).size) x
    (fun i => traceOutput (k i) (Numbering.fin (b i)) num (t i))
  forward : OrderTime (fun z : (i : I) × (p : Fin (b i) → Bit) × {v // U i p v} =>
      (k z.1).size)
      (fun z => wordPair (x z.1) (wordPair (switchWord (Numbering.fin (b z.1)) z.2.1)
        (List.ofFn z.2.2.val)))
      (fun z => bitTape (k z.1).elem ((((t z.1).equiv z.2.1).symm z.2.2).val))
  inverse : OrderTime (fun z : (i : I) × (p : Fin (b i) → Bit) ×
        {P : BoundedPolynomial (K i) (cap i) // ∀ a, P.val.eval a ∈ (t i).rows p a} =>
      (k z.1).size)
      (fun z => wordPair (x z.1) (bitTape (k z.1).elem z.2.2.val))
      (fun z => List.ofFn ((t z.1).equiv z.2.1 z.2.2).val)

variable [Fintype A] {x : I → List A} {k : ∀ i, Numbering (K i)} {num : Numbering Bit}

theorem TraceOrder.cost {r : ∀ i, TraceSolution (K i) (s i) (cap i)} (h : TraceOrder x k num r)
    (size : ∀ i, (x i).length ≤ 20 * (k i).size^2) (below : ∀ i, cap i < (k i).size)
    (hs : ∀ i, 2 ≤ s i) (fit : ∀ i, s i ≤ (k i).size) : TraceCost x k num r :=
  ⟨h.listing.output.orderTime 20 size, h.programOrder size hs fit,
    h.forwardOrder size, h.inverseOrder size below⟩

theorem DirectOrder.cost {t : ∀ i, TraceTable (K i) (Fin (b i)) (s i) (cap i) (U i)}
    (h : DirectOrder x k num t) (size : ∀ i, (x i).length ≤ 20 * (k i).size^2)
    (below : ∀ i, cap i < (k i).size) : DirectCost x k num t :=
  ⟨h.listing.output.orderTime 20 size, h.forwardOrder size, h.inverseOrder size below⟩

#print axioms TraceCost
#print axioms DirectCost
#print axioms TraceOrder.cost
#print axioms DirectOrder.cost

end Andreev.Bit
