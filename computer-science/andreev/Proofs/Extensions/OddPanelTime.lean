import PanelTargets
import OddCompiled
import SiteTime

namespace Andreev.OddPack

open Andreev.Bit Andreev.Network Andreev.Unroll DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n m s d : I → ℕ} {C : ∀ i, RawCircuit (n i) (m i)}

theorem panel_time (l : LayoutTime x s d)
    (circuit : WordTime x (fun i => circuitWord (C i))) (hm : ∀ i, m i ≤ s i) :
    TestTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i)))
      (fun i v => writePanel (compileBits (d i) (C i) (hm i)) v.1 v.2 = true) := by
  apply l.panelDigits
  apply TestTime.ofBools
  simpa only [slot, Numbering.rank, Equiv.symm_apply_apply] using
    circuit.compileBitsTime l.bound l.depth l.blocks hm

theorem panel_at {w : ∀ i, Panel (d i)} {a : ∀ i, PackSite (d i)}
    (l : LayoutTime x s d)
    (panel : TestTime x (fun i => (siteNumber (d i)).prod (panelNumber (d i)))
      (fun i v => w i v.1 v.2 = true))
    (arg : ValueTime x (fun i => siteNumber (d i)) a) :
    MapTime x (fun i => panelNumber (d i)) (fun _ => Numbering.bool) (fun i => w i (a i)) := by
  refine TestTime.toMap ?_ l.panelSize
  refine TestTime.build _ l.panelSize ?_
  intro J B _ y r v env hv
  exact (panel.pull r env).apply ((arg.pull r env).pair hv (l.panelSize.pull r env))

theorem extend_time {v : ∀ i, Fin (n i) → Bool}
    (ns : WordTime x (fun i => marks (n i))) (ss : WordTime x (fun i => marks (s i)))
    (bits : TestTime x (fun i => Numbering.fin (n i)) (fun i j => v i j = true)) :
    TestTime x (fun i => Numbering.fin (s i)) (fun i j => extend (s i) (v i) j = true) := by
  refine TestTime.build _ (SizeTime.fin ss) ?_
  intro J B _ y r a env arg
  have idx : WordTime y (fun j => marks (a j).val) := arg
  refine (idx.lt (env.trans (ns.reindex r))).ofDecide.truthCases ?_ ?_
  · let Q := {j : J // (a j).val < n (r j)}
    let i (j : Q) := r j.val
    let b (j : Q) : Fin (n (i j)) := ⟨(a j.val).val, j.property⟩
    have hb : ValueTime (fun j : Q => y j.val) (fun j => Numbering.fin (n (i j))) b :=
      idx.reindex Subtype.val
    refine ((bits.pull i (env.reindex Subtype.val)).apply hb).congr (fun _ => rfl) ?_
    intro j
    simp [extend, j.property, b]
  · refine (WordTime.fixed _ [truthBit (false = true)]).congr (fun _ => rfl) ?_
    intro j
    simp [extend, j.property]

#print axioms Andreev.OddPack.panel_time
#print axioms Andreev.OddPack.panel_at
#print axioms Andreev.OddPack.extend_time

end Andreev.OddPack
