import PackSignals
import LaneSiteTime
import SymbolNumber
import TruthTime

namespace Andreev.Bit

def recordNumber (d : ℕ) :=
  (siteNumber d).prod ((placeNumber d).prod Numbering.bool)

theorem siteNumber_size (d : ℕ) : (siteNumber d).size = 2 ^ d * 64 := rfl

theorem placeNumber_size (d : ℕ) : (placeNumber d).size = packSlots d * 4 := rfl

theorem recordNumber_size (d : ℕ) :
    (recordNumber d).size = (2 ^ d * 64) * (packSlots d * 4 * 2) := rfl

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {d : I → ℕ} {S R : ∀ i, Lane (d i) → Bool}

/-- Tabulate the source and return bits by site and position. -/
theorem packSignals_time
    (depth : WordTime x (fun i => marks (d i)))
    (w : WordTime x (fun i => marks (portWidth (d i))))
    (hs : TestTime x (fun i => laneNumber (d i)) (fun i a => S i a = true))
    (hr : TestTime x (fun i => laneNumber (d i)) (fun i a => R i a = true)) :
    TestTime x (fun i => recordNumber (d i))
      (fun i p => packSignals (S i) (R i) p.1 p.2.1 p.2.2 = true) := by
  have blocks : WordTime x (fun i => marks (2 ^ d i)) := by
    refine (w.div (WordTime.fixed x (marks 4))).congr (fun _ => rfl) ?_
    intro i
    simp [portWidth]
  have sites : SizeTime x (fun i => siteNumber (d i)) :=
    blocks.mul (WordTime.fixed x (marks 64))
  have slots : WordTime x (fun i => marks (packSlots (d i))) :=
    (depth.div (WordTime.fixed x (marks 64))).add (WordTime.fixed x (marks 1))
  have places : SizeTime x (fun i => placeNumber (d i)) :=
    slots.mul (WordTime.fixed x (marks 4))
  have bits : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  have lanes : SizeTime x (fun i => laneNumber (d i)) := depth.laneSizeTime w
  refine TestTime.build _ (sites.prod (places.prod bits)) ?_
  intro J B _ y s p env arg
  have bitSize := bits.pull s env
  have restSize := (places.pull s env).prod bitSize
  have cell := arg.fst restSize
  have rest := arg.snd restSize
  have place := rest.fst bitSize
  have bit := rest.snd bitSize
  let hit (j : J) (a : Lane (d (s j))) : Prop :=
    a.cell = (p j).1 ∧ a.place = (p j).2.1 ∧
      (if (p j).2.2 then R (s j) a else S (s j) a) = true
  have laneSize := lanes.pull s env
  have test : TestTime y (fun j => laneNumber (d (s j))) hit := by
    refine TestTime.build hit laneSize ?_
    intro K C _ z r a env' ha
    have entryEnv := env'.trans (env.reindex r)
    have entryDepth := entryEnv.trans (depth.reindex (s ∘ r))
    have entryWidth := entryEnv.trans (w.reindex (s ∘ r))
    have sameCell := (ha.cell entryDepth entryWidth).eq (cell.pull r env')
    have samePlace := (ha.place entryDepth entryWidth).eq (place.pull r env')
    have source := ((hs.pull s env).pull r env').apply ha
    have returnBit := ((hr.pull s env).pull r env').apply ha
    have select := (bit.pull r env').toSymbol
    have signal : WordTime z (fun k => [truthBit
        ((if (p (r k)).2.2 then R (s (r k)) (a k) else S (s (r k)) (a k)) = true)]) := by
      refine (select.cond returnBit source).congr (fun _ => rfl) ?_
      intro k
      cases (p (r k)).2.2 <;> rfl
    exact sameCell.truthAnd (samePlace.truthAnd signal)
  refine (test.any laneSize).congr (fun _ => rfl) ?_
  intro j
  congr 1
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_iff, truthBit_iff, packSignals, truthBit_iff]

#print axioms Andreev.Bit.recordNumber
#print axioms Andreev.Bit.siteNumber_size
#print axioms Andreev.Bit.placeNumber_size
#print axioms Andreev.Bit.recordNumber_size
#print axioms Andreev.Bit.packSignals_time

end Andreev.Bit
