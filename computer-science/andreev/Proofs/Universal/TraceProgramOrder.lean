import TraceOrder
import TraceSource
import TraceBits

namespace Andreev.Bit

open DG29.TraceControls Andreev.Unroll

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {num : Numbering Bit} {s cap : I → ℕ}
  {r : ∀ i, TraceSolution (K i) (s i) (cap i)}

theorem TraceOrder.programOrder (h : TraceOrder x k num r)
    (size : ∀ i, (x i).length ≤ 20 * (k i).size^2)
    (hs : ∀ i, 2 ≤ s i) (fit : ∀ i, s i ≤ (k i).size) :
    OrderTime (fun z : (i : I) × TraceSource (s i) => (k z.1).size)
      (fun z => wordPair (x z.1) (circuitWord z.2.C))
      (fun z => switchWord (r z.1).index ((r z.1).compile z.2.C z.2.fit)) := by
  let J := (i : I) × TraceSource (s i)
  let y := fun z : J => wordPair (x z.1) (circuitWord z.2.C)
  have w := WordTime.self y
  have p := h.program J (fun z => z.1) (fun z => z.2.C) (fun z => z.2.fit) w.left w.right
  have a : SizeTime y (fun z => (r z.1).index) :=
    w.left.trans (h.listing.size.reindex (fun z : J => z.1))
  have out := (switchWord_time_iff num a).mpr p
  apply out.orderTime 30
  intro z
  rw [wordPair_length]
  have u := size z.1
  have v := z.2.length (hs z.1) (fit z.1)
  omega

#print axioms TraceOrder.programOrder

end Andreev.Bit
