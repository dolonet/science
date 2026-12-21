import GivenDirect
import ZeroFront

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)} {m s cap n g : I → ℕ}
  {C : ∀ i, RawCircuit (n i) (g i)}

/-- The separate-table part of Theorem 3. There are n data addresses
and no switches, even when the size budget exceeds both n and g. -/
theorem separate_order (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit)
    (ss : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (ns : WordTime x (fun i => marks (n i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i)
    (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, 2^40 * s i ≤ 2^m i) (low : ∀ i, 2^40 * s i ≤ cap i)
    (high : ∀ i, 2^40 * s i ≤ Fintype.card (K i) - cap i) :
    letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
    letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
    ∃ a : ∀ i, TraceTable (K i) (Fin 0) (n i) (cap i)
        (fun _ x => (C i).accepted x), DirectOrder x k num a := by
  letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
  letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
  choose C' word accepts using fun i => zero_front (C i)
  have hc : WordTime x (fun i => circuitWord (C' i)) := by
    simpa only [word] using circuit
  have result := h.directOrder (C := C') card num ss caps (WordTime.fixed x (marks 0)) ns hc hg
    hs wide low high
  let Good := fun U : ∀ i, (Fin 0 → Bit) → (Fin (n i) → Bool) → Prop =>
    ∃ a : ∀ i, TraceTable (K i) (Fin 0) (n i) (cap i) (U i), DirectOrder x k num a
  exact Eq.mp (congrArg Good (funext accepts)) result

#print axioms separate_order

end Andreev.Bit
