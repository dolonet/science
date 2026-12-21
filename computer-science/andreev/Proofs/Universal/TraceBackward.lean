import TraceOrder
import DirectOrder
import OrderBound
import TraceBits

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {num : Numbering Bit} {s cap : I → ℕ}
  {r : ∀ i, TraceSolution (K i) (s i) (cap i)}
  {b : I → ℕ} {U : ∀ i, (Fin (b i) → Bit) → (Fin (s i) → Bool) → Prop}
  {t : ∀ i, TraceTable (K i) (Fin (b i)) (s i) (cap i) (U i)}

private theorem inverseInput_length (i : I) (P : BoundedPolynomial (K i) (cap i))
    (size : (x i).length ≤ 20 * (k i).size^2) (below : cap i < (k i).size) :
    (wordPair (x i) (bitTape (k i).elem P)).length ≤ 21 * (k i).size^2 := by
  rw [wordPair_length, bitTape_length]
  have tape : (cap i + 1) * (k i).size ≤ (k i).size^2 := by
    rw [pow_two]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_of_lt below)
  calc
    _ ≤ 20 * (k i).size^2 + (k i).size^2 := Nat.add_le_add size tape
    _ = _ := by ring

/-- Recover the data word of a fitting polynomial for a universal trace table. -/
theorem TraceOrder.inverseOrder (h : TraceOrder x k num r)
    (size : ∀ i, (x i).length ≤ 20 * (k i).size^2)
    (below : ∀ i, cap i < (k i).size) :
    OrderTime (fun z : (i : I) × (p : (r i).W → Bit) × (r i).Fit p => (k z.1).size)
      (fun z => wordPair (x z.1) (bitTape (k z.1).elem z.2.2.val))
      (fun z => List.ofFn ((r z.1).table.equiv z.2.1 z.2.2).val) := by
  let J := (i : I) × (p : (r i).W → Bit) × (r i).Fit p
  let input (z : J) := wordPair (x z.1) (bitTape (k z.1).elem z.2.2.val)
  have read := WordTime.self input
  have decode := h.decode J (fun z => z.1) (fun z => z.2.1) (fun z => z.2.2)
    read.left read.right
  exact decode.toBools.orderTime 21
    (fun z => inverseInput_length z.1 z.2.2.val (size z.1) (below z.1))

/-- Recover the data word of a fitting polynomial for a direct trace table. -/
theorem DirectOrder.inverseOrder (h : DirectOrder x k num t)
    (size : ∀ i, (x i).length ≤ 20 * (k i).size^2)
    (below : ∀ i, cap i < (k i).size) :
    OrderTime (fun z : (i : I) × (p : Fin (b i) → Bit) ×
        {P : BoundedPolynomial (K i) (cap i) // ∀ a, P.val.eval a ∈ (t i).rows p a} =>
      (k z.1).size)
      (fun z => wordPair (x z.1) (bitTape (k z.1).elem z.2.2.val))
      (fun z => List.ofFn ((t z.1).equiv z.2.1 z.2.2).val) := by
  let J := (i : I) × (p : Fin (b i) → Bit) ×
    {P : BoundedPolynomial (K i) (cap i) // ∀ a, P.val.eval a ∈ (t i).rows p a}
  let input (z : J) := wordPair (x z.1) (bitTape (k z.1).elem z.2.2.val)
  have read := WordTime.self input
  have decode := h.decode J (fun z => z.1) (fun z => z.2.1) (fun z => z.2.2)
    read.left read.right
  exact decode.toBools.orderTime 21
    (fun z => inverseInput_length z.1 z.2.2.val (size z.1) (below z.1))

end Andreev.Bit

#print axioms Andreev.Bit.TraceOrder.inverseOrder
#print axioms Andreev.Bit.DirectOrder.inverseOrder
