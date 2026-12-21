import DirectSlice
import SwapTime

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {r n g s d : I → ℕ} {C : ∀ i, RawCircuit (r i + n i) (g i)}

/-- Describe the fixed compact program in the same coordinates used by
the direct reading construction. -/
theorem LayoutTime.compileFixedPanel (l : LayoutTime x s d) (num : Numbering Bit)
    (big : ∀ i, 2*s i < 2^(d i))
    (circuit : WordTime x (fun i => circuitWord (C i))) (hg : ∀ i, g i ≤ s i) :
    MapTime x (fun i => Compact.tapNumber (s i) (d i)) (fun _ => num)
      (fun i => fixedPanel (d i) (C i) (hg i)) := by
  refine (l.compileCompact num big circuit hg).congr (fun _ => rfl) ?_
  intro i
  dsimp only
  rw [fixedPanel_of_big (big i) (C i) (hg i)]

#print axioms LayoutTime.compileFixedPanel

end Andreev.Bit
