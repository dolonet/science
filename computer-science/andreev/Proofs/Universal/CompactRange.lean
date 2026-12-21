import CompactOrder
import TraceGiven

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (K i)] [∀ i, DecidableEq (F i)]
  [∀ i, CharP (F i) 2] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {q : ∀ i, SquareField (F i) (K i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}
  [∀ i, CharP (K i) 2] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  {cap : I → ℕ} {B : ℕ}

/-- The trace construction with the larger gap that pays for all external checks. -/
theorem QuadraticTime.compactOrder (h : QuadraticTime x f k q)
    (size : Compact.Linear B) (num : Numbering Bit)
    (ns : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (hf : ∀ i, Fintype.card (F i) = 2^m i) (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, 2^40 * s i ≤ 2^m i) (low : ∀ i, 2^40 * s i ≤ cap i)
    (high : ∀ i, 2^40 * s i * m i ≤ Fintype.card (K i) - cap i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small B ∧ (r i).index.size = Compact.count (s i) (networkDepth (s i)) := by
  have hk (i : I) : Fintype.card (K i) = 2^(2*m i) := by
    rw [(q i).card, hf i, ← pow_mul, Nat.mul_comm]
  have bounds := fun i => standard_trace_bounds (hs i) (wide i) (low i) (high i)
  have big := fun i => (bounds i).1
  have space := fun i => (bounds i).2.2.1
  have room : ∀ i, 22 * packSlots (networkDepth (s i)) + 5 ≤ m i := by
    intro i
    have size := (bounds i).2.2.2.1
    omega
  have fit (i : I) : 4 * panelLength (s i) (networkDepth (s i)) ≤ Fintype.card (F i) := by
    rw [hf i]
    exact (bounds i).2.2.2.2.1
  have layout := ns.layout hs
  obtain ⟨e,frame⟩ := h.base.frame hf (h.ext.size.squareExponent hk) num
  obtain ⟨T,Y,z,S,rows,prop⟩ := h.panelRows frame layout big space fit
  letI : ∀ i, Fintype (Y i) := fun i => Fintype.ofEquiv _ (z i).elem
  have site := fun i => (prop i).2.2.1
  obtain ⟨c,ct⟩ := rows.exactControls h.ext frame layout big space room hf hk fit
    (fun i => (prop i).2.1) site (fun i => (prop i).2.2.2)
  have gap := fun i => (bounds i).2.2.2.2.2
  obtain ⟨Z,zeros,hd,card⟩ := ct.compactZeros h.ext.size layout caps
    (fun i => (gap i).1) (fun i => (gap i).2.1)
  exact ct.compactOrder rows h.ext frame layout site zeros hd card caps
    (fun i => (gap i).2.2) size hs (fun i => (bounds i).2.1)

section
variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)} {m s cap : I → ℕ} {B : ℕ}

/-- Build the compact table from the extension field alone. -/
theorem FieldTime.compactOrder [∀ i, Algebra Bit (K i)] (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i)
    (size : Compact.Linear B) (num : Numbering Bit)
    (ns : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, 2^40 * s i ≤ 2^m i) (low : ∀ i, 2^40 * s i ≤ cap i)
    (high : ∀ i, 2^40 * s i * m i ≤ Fintype.card (K i) - cap i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small B ∧ (r i).index.size = Compact.count (s i) (networkDepth (s i)) := by
  classical
  letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
  obtain ⟨a, tower, hf, q, f, qt⟩ := h.squareBase card
  letI := a
  letI := tower
  exact qt.compactOrder size num ns caps hf hs wide low high

end

#print axioms QuadraticTime.compactOrder
#print axioms FieldTime.compactOrder

end Andreev.Bit
