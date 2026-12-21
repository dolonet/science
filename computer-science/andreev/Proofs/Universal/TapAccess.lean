import TapFillTime
import ExpandTime
import CompactField
import ArrayMaps

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ} {e : ∀ i, BitFrame (F i) (m i)}
  {num : Numbering Bit} {u : ∀ i, Compact.Tap (s i) (d i) → Bit}
  {v : ∀ i, Fin (s i) → Bool}

/-- Expand all local views from the values at the actual switch taps. -/
theorem LayoutTime.compactControls (l : LayoutTime x s d)
    (bits : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num) u) :
    TestTime x (fun i => panelCoordNumber (d i))
      (fun i j => Compact.controls (u i) j.1 j.2 = true) :=
  Compact.expand_panel_time l (l.fillTime (bits.digits l.tapSize))

/-- Compute the array in the inverse map even when the input is rejected. -/
theorem FrameTime.runCompact (t : FrameTime x f num e) (l : LayoutTime x s d)
    (big : ∀ i, 2 * s i < 2 ^ d i)
    (input : TestTime x (fun i => Numbering.fin (s i)) (fun i j => v i j = true))
    (bits : MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num) u) :
    MapTime x (fun i => pointNumber (s i) (d i)) f
      (fun i => (e i).packArray (v i) (runRecords (Compact.controls (u i)) (v i))) := by
  have access : PanelInputTime x s d (fun i => Compact.controls (u i)) v :=
    ⟨l, big, input, l.compactControls bits⟩
  exact t.packArray l input access.records

end Andreev.Bit

#print axioms Andreev.Bit.LayoutTime.compactControls
#print axioms Andreev.Bit.FrameTime.runCompact
