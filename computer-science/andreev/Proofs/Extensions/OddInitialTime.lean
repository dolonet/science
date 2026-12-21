import OddDigitTime
import OddRadixTime
import OddEquiv
import OddFront
import RunRecords
import SumDomain

namespace Andreev.OddPack

open Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {s d p : I → ℕ} {g : ∀ i, Layout (F i) (p i) (s i) (d i)}
  {w : ∀ i, Panel (d i)} {v : ∀ i, Fin (s i) → Bool}

/-- Compute the input and site entries of the initial assignment. -/
theorem Clock.initialTime (h : Clock x f g) (input : PanelInputTime x s d w v) :
    MapTime x (fun i => places (s i) (d i)) f (fun i => initial (w i) (v i)) := by
  have inputs := SizeTime.fin h.layout.bound
  have sites := h.layout.siteSize
  have bits : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have readInput := input.input.toMap inputs
  have readRecords := TestTime.toMap input.records (sites.prod h.layout.signalSize)
  refine MapTime.sumDom (a := fun i => initial (w i) (v i))
    inputs sites h.ops.size ?_ ?_
  · refine MapTime.build _ inputs h.ops.size ?_
    intro J B _ y r a env ha
    have read := (readInput.pull r env).apply (bits.pull r env) ha
    exact (h.pull r env).bitTime read.toSymbol
  · refine MapTime.build _ sites h.ops.size ?_
    intro J B _ y r a env ha
    have clock := h.pull r env
    have signalSize := clock.layout.signalSize
    have siteBits : MapTime y (fun j => signalNumber (d (r j))) (fun _ => Numbering.bool)
        (fun j q => runRecords (w (r j)) (v (r j)) (a j) q.1 q.2) := by
      refine MapTime.build _ signalSize (bits.pull r env) ?_
      intro K C _ z t q env' hq
      have args := (ha.pull t env').pair hq (signalSize.pull t env')
      exact ((readRecords.pull r env).pull t env').apply ((bits.pull r env).pull t env') args
    exact clock.codeTime (index_time clock.layout clock.recordSize siteBits)

#print axioms Andreev.OddPack.Clock.initialTime

end Andreev.OddPack
