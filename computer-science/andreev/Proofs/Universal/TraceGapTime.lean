import TraceLength
import TruthTime
import WordArith

namespace Andreev.Bit

/-- Decide whether the trace construction fits in the field order left by the cap. -/
theorem SizeTime.traceGap {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {k : ∀ i, Numbering (K i)} {m s cap : I → ℕ} (ks : SizeTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i)
    (ss : WordTime x (fun i => marks (s i)))
    (caps : WordTime x (fun i => marks (cap i))) :
    WordTime x (fun i => [truthBit (2 ^ 40 * s i * m i ≤ Fintype.card (K i) - cap i)]) := by
  have ms := ks.squareExponent (fun i => square_power_card (card i))
  have size : WordTime x (fun i => marks ((k i).size)) := ks
  have order : WordTime x (fun i => marks (Fintype.card (K i))) := by
    refine size.congr (fun _ => rfl) (fun i => congrArg marks ?_)
    simpa using Fintype.card_congr (k i).elem
  exact ((((WordTime.fixed x (marks (2 ^ 40))).mul ss).mul ms).le
    (order.sub caps)).ofDecide

end Andreev.Bit

#print axioms Andreev.Bit.SizeTime.traceGap
