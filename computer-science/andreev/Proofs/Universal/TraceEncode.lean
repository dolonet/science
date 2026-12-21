import PanelListing
import AnswerTable
import PadCoefficients
import ProgramShift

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
  {big : ∀ i, 2 * s i < 2 ^ d i} {space : ∀ i, d i + 12 ≤ m i}
  {room : ∀ i, 32 * packSlots (d i) + 5 ≤ m i}
  {c : ∀ i, ControlData (S i) (panelLength (s i) (d i)) (hK i)
    ((e i).reads ((e i).embed (big i) (space i))) (e i).coord (panelEmbedding (s i) (room i))}
  {cap : I → ℕ}
  {Z : ∀ i, Finset (K i)} {u : ∀ i, (c i).switches → Bit}

open Andreev.Projection

/-- Write the padded polynomial directly from the input and switch bits. -/
theorem ControlTime.traceEncode
    (ct : ControlTime x k (fun i => panelCoordNumber (d i)) num c)
    (rows : RowTime x (fun i => pointNumber (s i) (d i)) z f k S)
    (ops : FieldTime x k) (t : FrameTime x f num e) (l : LayoutTime x s d)
    (site : ∀ i, (S i).site = Equiv.refl _)
    (zeros : TestTime x k (fun i a => a ∈ Z i))
    (caps : WordTime x (fun i => marks (cap i)))
    (hk : ∀ i, (Z i).card + 3 * panelLength (s i) (d i) = cap i + 1)
    (small : ∀ i, cap i < Fintype.card (K i))
    (prog : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) u)
    {v : ∀ i, Fin (s i) → Bool}
    (input : TestTime x (fun i => Numbering.fin (s i)) (fun i j => v i j = true))
    (V : ∀ i, BoundedPolynomial (K i) (cap i))
    (eq : ∀ i, (V i).val = Andreev.rootProduct (Z i) *
      ((c i).answer ((e i).packArray (v i)
        (runRecords (toPanel ((c i).shift (u i))) (v i))) (u i)).val) :
    WordTime x (fun i => bitTape (k i).elem (V i)) := by
  have shift := ct.apply ops.size l.panelCoordSize prog
  have values := t.runArray l big input shift
  have data : MapTime x (fun i => Numbering.fin (s i))
      (fun i => pointNumber (s i) (d i)) (fun i j => (S i).site (.inl j)) := by
    simpa only [site, Equiv.refl_apply] using l.inputLocations
  have answer := ct.answer rows t.ops.size ops l.panelLength t.width (SizeTime.fin l.bound)
    t.bits data values prog
  exact ops.padCoefficients zeros caps ((WordTime.fixed x (marks 3)).mul l.panelLength)
    (fun i => Nat.mul_pos (by decide) (panelLength_pos _ _)) hk small _ V eq answer

#print axioms ControlTime.traceEncode

end Andreev.Bit
