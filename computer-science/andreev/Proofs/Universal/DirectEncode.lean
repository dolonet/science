import FixedCompiler
import TapAccess
import DirectTrace
import JointTime
import ArrayMaps
import DirectAnswer
import PanelLength
import PanelTargets
import PadCoefficients
import QuadraticTime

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
  {hK : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)}
  {T : ∀ i, Finset (K i)} {Y : I → Type} [∀ i, Fintype (Y i)] {z : ∀ i, Numbering (Y i)}
  {S : ∀ i, RowSystem (F i) (K i) (PackPoint (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i) ⊕ Fin (s i)) (T i)}
  {cap r n g : I → ℕ} {Z : ∀ i, Finset (K i)}
open Andreev.Network Andreev.Projection Andreev.Unroll
variable {C : ∀ i, RawCircuit (r i + n i) (g i)}
  {p : ∀ i, Fin (r i) → Bit} {v : ∀ i, Fin (n i) → Bool}

/-- Compute the padded coefficient tape from the circuit and joint input. -/
theorem RowTime.directEncode
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : QuadraticTime x f k q) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (space : ∀ i, d i + 12 ≤ m i)
    (ht : ∀ i, (S i).TransferProperty (panelLength (s i) (d i))
      ((e i).reads ((e i).embed (big i) (space i))))
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (caps : WordTime x (fun i => marks (cap i)))
    (hk : ∀ i, (Z i).card + panelLength (s i) (d i) = cap i + 1)
    (small : ∀ i, cap i < Fintype.card (K i))
    (rs : WordTime x (fun i => marks (r i))) (ns : WordTime x (fun i => marks (n i)))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i)
    (cut : ∀ i, r i + n i ≤ s i)
    (prog : MapTime x (fun i => Numbering.fin (r i)) (fun _ => num) p)
    (input : TestTime x (fun i => Numbering.fin (n i)) (fun i j => v i j = true))
    (V : ∀ i, BoundedPolynomial (K i) (cap i))
    (eq : ∀ i (U : Poly (K i) (panelLength (s i) (d i))), (S i).polyAuxiliary U.val = 0 →
      (S i).polyFirst U.val = fixedArray (e i) (d i) (C i) (hg i) (p i) (v i) →
      (V i).val = Andreev.rootProduct (Z i) * U.val) :
    WordTime x (fun i => bitTape (k i).elem (V i)) := by
  have joint := joint_time rs ns l.bound cut prog input
  have panel : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num)
      (fun i => fixedPanel (d i) (C i) (hg i)) :=
    l.compileFixedPanel num big circuit hg
  have values : MapTime x (fun i => pointNumber (s i) (d i)) f
      (fun i => fixedArray (e i) (d i) (C i) (hg i) (p i) (v i)) :=
    t.runCompact l big joint panel
  obtain ⟨U, coeff, answer⟩ :=
    rows.directAnswer ops.base ops.ext ops.emb l.panelLength ht values
  exact ops.ext.padCoefficients zeros caps l.panelLength (fun i => panelLength_pos _ _)
    hk small U V (fun i => eq i (U i) (answer i).1 (answer i).2.1) coeff

end Andreev.Bit

#print axioms Andreev.Bit.RowTime.directEncode
