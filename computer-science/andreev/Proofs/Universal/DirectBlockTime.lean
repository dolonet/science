import PrivatePanel
import TapTest
import ArrayRuleTime
import ReadArrayTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)] {f : ∀ i, Numbering (F i)}
  {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)} {num : Numbering Bit}
  {v w : ∀ i, F i} {a : ∀ i, PackSite (d i)} {j : ∀ i, PackPoint (s i) (d i)}
  {u : ∀ i, Compact.Tap (s i) (d i) → Bit}

theorem FrameTime.directBlock (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i) (room : ∀ i, 22 * packSlots (d i) + 5 ≤ m i)
    (panel : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num) u)
    (site : ValueTime x (fun i => siteNumber (d i)) a) (hv : ValueTime x f v)
    (hw : ValueTime x f w) :
    WordTime x (fun i => [truthBit ((e i).recordField
      (Compact.unpackRecord (e i) (room i) (v i)) = v i ∧
      SiteRule (big i) (a i) (Compact.unpackRecord (e i) (room i) (v i))
        (Compact.controls (Compact.probes (e i) (room i) (s i) (w i) + u i) (a i)))]) := by
  have read := t.probeTime l room hw
  refine t.compactViewTest l big room site hv
    (u := fun i => Compact.probes (e i) (room i) (s i) (w i) + u i) ?_
  refine MapTime.build _ l.tapSize (WordTime.fixed x _) ?_
  intro J B _ y g j env arg
  have two : SizeTime y (fun _ => num) := WordTime.fixed y _
  have raw := (read.pull g env).apply two arg
  have bit := (panel.pull g env).apply two arg
  exact (raw.toSymbol.two bit.toSymbol (· + ·)).toValue num

end Andreev.Bit

#print axioms Andreev.Bit.FrameTime.directBlock
