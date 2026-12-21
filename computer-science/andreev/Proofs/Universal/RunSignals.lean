import SourceTick
import ReturnTick
import PrepareSignals
import FoldSignals

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d k : I → ℕ} {p : ∀ i, Panel (d i)} {v : ∀ i, Fin (s i) → Bool}
  {S R : ∀ i, Lane (d i) → Bool}

theorem PanelInputTime.advance (t : PanelInputTime x s d p v)
    (wire : ∀ i, Wiring ((p i).program (s i)) (v i) (S i) (R i))
    (ks : WordTime x (fun i => marks (k i)))
    (hs : TestTime x (fun i => laneNumber (d i)) (fun i a => priorS (k i) (S i) a = true))
    (hr : TestTime x (fun i => laneNumber (d i)) (fun i a => priorR (k i) (R i) a = true)) :
    TestTime x (fun i => laneNumber (d i)) (fun i a => priorS (k i+1) (S i) a = true) ∧
    TestTime x (fun i => laneNumber (d i)) (fun i a => priorR (k i+1) (R i) a = true) := by
  have ready := t.ready wire hs hr
  have lanes := t.layout.depth.laneSizeTime t.layout.width
  constructor
  · refine TestTime.build _ lanes ?_
    intro J B _ w f a env arg
    have r := ready.pull f env
    refine WordTime.tick (a := fun j => S (f j) (a j)) (env.trans (ks.reindex f))
      (r.input.layout.sourceKeyTime arg) ((hs.pull f env).apply arg) ?_
    exact (r.pull Subtype.val (WordTime.self _)).sourceAt
      (arg.pull Subtype.val (WordTime.self _)) (fun j => j.property)
  · refine TestTime.build _ lanes ?_
    intro J B _ w f a env arg
    have r := ready.pull f env
    refine WordTime.tick (a := fun j => R (f j) (a j)) (env.trans (ks.reindex f))
      (r.input.layout.returnKeyTime arg) ((hr.pull f env).apply arg) ?_
    exact (r.pull Subtype.val (WordTime.self _)).returnAt
      (arg.pull Subtype.val (WordTime.self _)) (fun j => j.property)

/-- Compute both arrays from the panel and input. The equations identify
the target of the iteration without supplying any signal to the machine. -/
theorem PanelInputTime.signals (t : PanelInputTime x s d p v)
    (wire : ∀ i, Wiring ((p i).program (s i)) (v i) (S i) (R i)) :
    TestTime x (fun i => laneNumber (d i)) (fun i a => S i a = true) ∧
    TestTime x (fun i => laneNumber (d i)) (fun i a => R i a = true) := by
  have start := t.layout.blankStart (S := S) (R := R)
  have both := TestTime.foldPair (x := x) (e := fun i => laneNumber (d i))
    (t.layout.depth.laneSizeTime t.layout.width)
    t.layout.signalSteps (fun i j a => priorS j (S i) a = true)
      (fun i j a => priorR j (R i) a = true) start.1 start.2 (by
        intro J B _ w f j env index hs hr
        exact (t.pull f env).advance (S := fun u => S (f u)) (R := fun u => R (f u))
          (fun u => wire (f u)) index hs hr)
  simpa only [priorS_done, priorR_done] using both

#print axioms PanelInputTime.advance
#print axioms PanelInputTime.signals

end Andreev.Bit
