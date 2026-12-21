import TraceSubfield
import TraceQuadratic
import GivenSquare

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
  {k : ∀ i, Numbering (K i)} {m s cap : I → ℕ} {B : ℕ}

/-- The fixed-point enumeration supplies the base arithmetic for both regimes. -/
theorem FieldTime.squareBase [∀ i, Algebra Bit (K i)] (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i) :
    ∃ a : ∀ i, Algebra (GaloisField 2 (m i)) (K i),
      letI := a
      (∀ i, IsScalarTower Bit (GaloisField 2 (m i)) (K i)) ∧
      (∀ i, Fintype.card (GaloisField 2 (m i)) = 2 ^ m i) ∧
      ∃ (q : ∀ i, SquareField (GaloisField 2 (m i)) (K i))
        (f : ∀ i, Numbering (GaloisField 2 (m i))), QuadraticTime x f k q := by
  let a := fun i => Classical.choose (binary_square (card i))
  letI : ∀ i, Algebra (GaloisField 2 (m i)) (K i) := a
  have prop := fun i => Classical.choose_spec (binary_square (card i))
  have hf := fun i => (prop i).2.2
  let q := fun i => Classical.choice (prop i).2.1
  exact ⟨a, fun i => (prop i).1, hf, q, h.numberBase q hf⟩

theorem FieldTime.traceOrder [∀ i, Algebra Bit (K i)] (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i)
    (size : PanelLinear B) (num : Numbering Bit)
    (ns : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, 2^40 * s i ≤ 2^m i) (low : ∀ i, 2^40 * s i ≤ cap i)
    (high : ∀ i, 2^40 * s i * m i ≤ Fintype.card (K i) - cap i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small B ∧ (r i).index.size = switchCount (networkDepth (s i)) := by
  classical
  letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
  obtain ⟨a, tower, hf, q, f, qt⟩ := h.squareBase card
  letI := a
  letI := tower
  exact qt.traceOrder size num ns caps hf hs wide low high

/-- Only the extension field operations and the two unary budgets are timed inputs. -/
theorem trace_switches_large_gap (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i)
    (size : PanelLinear B) (num : Numbering Bit)
    (ns : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, 2^40 * s i ≤ 2^m i) (low : ∀ i, 2^40 * s i ≤ cap i)
    (high : ∀ i, 2^40 * s i * m i ≤ Fintype.card (K i) - cap i) :
    letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
    letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small B ∧ s i * (Nat.log 2 (s i) + 1) ≤ (r i).index.size ∧
        (r i).index.size ≤ 10240 * (s i * (Nat.log 2 (s i) + 1)) := by
  letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
  letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
  obtain ⟨r, order, bound⟩ := h.traceOrder card size num ns caps hs wide low high
  refine ⟨r, order, fun i => ⟨(bound i).1, ?_⟩⟩
  rw [(bound i).2]
  exact ⟨switchCount_lower (hs i), switchCount_upper (hs i)⟩

#print axioms FieldTime.squareBase
#print axioms FieldTime.traceOrder
#print axioms trace_switches_large_gap

end Andreev.Bit
