import OddSpec
import OddInitialTime
import OddPanelTime
import DirectAnswer
import PadCoefficients
import QuadraticTime

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Two Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)] [∀ i, Algebra (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {s d p m n r : I → ℕ} [∀ i, CharP (F i) (p i)] [∀ i, DecidableEq (F i)]
  {g : ∀ i, Layout (F i) (p i) (s i) (d i)} {q : ∀ i, SquareField (F i) (K i)}
  {T Z : ∀ i, Finset (K i)} {Y : I → Type} {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (Place (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i)) (T i)}
  {C : ∀ i, RawCircuit (n i) (m i)} {t : ∀ i, ReadableTable (K i) (r i) (C i).accepted}

/-- Compute the padded coefficient tape for an accepting circuit input. -/
theorem Clock.forward (h : Clock x f g) (big : ∀ i, 2 * s i < 2 ^ d i)
    (rows : RowTime x (fun i => places (s i) (d i)) z f k S)
    (ext : QuadraticTime x f k q) (zeros : TestTime x k (fun i a => a ∈ Z i))
    (circuit : WordTime x (fun i => circuitWord (C i)))
    (hm : ∀ i, m i ≤ s i) (hn : ∀ i, n i ≤ s i)
    (spec : ∀ i, TableSpec (big i) (C i) (hm i) (hn i) (S i) (Z i) (t i))
    (ht : ∀ i, (S i).TransferProperty (spanSize (s i) (d i)) (g i).reads)
    (ls : WordTime x (fun i => marks (spanSize (s i) (d i))))
    (cap : WordTime x (fun i => marks (r i)))
    (hk : ∀ i, (Z i).card + spanSize (s i) (d i) = r i + 1)
    (small : ∀ i, r i < Fintype.card (K i))
    (b : ∀ i, {v // (C i).accepted v}) (bits : WordTime x (fun i => List.ofFn (b i).val)) :
    WordTime x (fun i => bitTape (k i).elem (forwardPoly (t i) (b i))) := by
  have input : TestTime x (fun i => Numbering.fin (n i)) (fun i j => (b i).val j = true) :=
    TestTime.ofBools bits
  have extended := extend_time (circuitWord_inputCount_time circuit) h.layout.bound input
  have values := h.initialTime ⟨h.layout, big, extended, panel_time h.layout circuit hm⟩
  obtain ⟨U, coeff, answer⟩ := rows.directAnswer h.ops ext.ext ext.emb ls ht values
  have positive (i : I) : 0 < spanSize (s i) (d i) := by
    unfold spanSize
    positivity
  exact ext.ext.padCoefficients zeros cap ls positive hk small U
    (fun i => forwardPoly (t i) (b i))
    (fun i => (spec i).back (b i) (U i) (answer i).1 (answer i).2.1) coeff

#print axioms Andreev.OddPack.Clock.forward

end Andreev.OddPack
