import PanelTime
import ScalarBits
import CompileBitsTime

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m s d : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

noncomputable def panelTarget {s d : ℕ} (σ : Setting s d) (j : PackSite d × PanelBit d) :=
  scalarBit (writePanel σ j.1 j.2)

theorem LayoutTime.compilePanel (t : LayoutTime x s d) (num : Numbering Bit)
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i) :
    MapTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i))) (fun _ => num)
      (fun i => panelTarget (compileBits (d i) (C i) (hm i))) := by
  let σ (i : I) := compileBits (d i) (C i) (hm i)
  have setting : TestTime x (fun i => programNumber (s i) (d i))
      (fun i j => σ i (slot (s i) (d i) j) = true) := by
    refine TestTime.ofBools ?_
    simpa only [slot, Numbering.rank, Equiv.symm_apply_apply, σ] using
      circuit.compileBitsTime t.bound t.depth t.blocks hm
  exact (t.panelDigits setting).scalar (t.siteSize.prod t.panelSize) num

#print axioms LayoutTime.compilePanel

end Andreev.Bit
