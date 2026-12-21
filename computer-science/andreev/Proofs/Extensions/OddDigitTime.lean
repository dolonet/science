import RecordDigits
import SiteTime
import RawClock
import FieldRecord
import TruthLoops
import InverseNumber

namespace Andreev.OddPack

open Andreev.Bit DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

/-- Write the site record by reading the digit at each signal rank. -/
theorem record_time (l : LayoutTime x s d)
    (radix : WordTime x (fun i => marks (2 ^ (8 * packSlots (d i)))))
    {n : ∀ i, Fin (2 ^ (8 * packSlots (d i)))}
    (arg : WordTime x (fun i => marks (n i).val)) :
    MapTime x (fun i => Andreev.Bit.signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => recordEquiv (d i) (n i) q.1 q.2) := by
  refine MapTime.build _ l.signalSize (WordTime.fixed x (marks 2)) ?_
  intro J B _ y f q env rank
  have digit := (env.trans (radix.reindex f)).bitDigit (env.trans (arg.reindex f)) rank
    (fun j => by
      rw [← signal_width]
      exact ((Andreev.Bit.signalNumber (d (f j))).rank (q j)).isLt)
  apply WordTime.toValue _ Numbering.bool
  simpa only [recordEquiv_apply, readRecord, digitBit, Nat.testBit_to_div_mod] using digit

/-- Recover the unique code by comparing all signal entries for each candidate. -/
theorem index_time (l : LayoutTime x s d)
    (radix : WordTime x (fun i => marks (2 ^ (8 * packSlots (d i)))))
    {r : ∀ i, SiteRecord (d i)}
    (arg : MapTime x (fun i => Andreev.Bit.signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => r i q.1 q.2)) :
    WordTime x (fun i => marks (((recordEquiv (d i)).symm (r i)).val)) := by
  let code := fun i => Numbering.fin (2 ^ (8 * packSlots (d i)))
  have count : SizeTime x code := radix
  have test : TestTime x code (fun i n => recordEquiv (d i) n = r i) := by
    refine TestTime.build _ count ?_
    intro J B _ y f n env hn
    have lay := l.pull f env
    have computed := record_time lay (env.trans (radix.reindex f)) hn
    have target := arg.pull f env
    have two : SizeTime y (fun _ => Numbering.bool) := WordTime.fixed y (marks 2)
    have all := WordTime.forallIndex (fun j q =>
        recordEquiv (d (f j)) (n j) q.1 q.2 = r (f j) q.1 q.2) lay.signalSize (by
      intro K C _ z g q input hq
      exact ((computed.pull g input).apply (two.pull g input) hq).eq
        ((target.pull g input).apply (two.pull g input) hq))
    refine all.congr (fun _ => rfl) ?_
    intro j
    congr 1
    apply congrArg truthBit
    apply propext
    constructor
    · intro h
      funext a b
      exact h (a, b)
    · rintro h ⟨a, b⟩
      rw [h]
  have recovered : ValueTime x code (fun i => (recordEquiv (d i)).symm (r i)) :=
    test.unique count (fun i n => (recordEquiv (d i)).eq_symm_apply.symm)
  exact recovered

#print axioms Andreev.OddPack.record_time
#print axioms Andreev.OddPack.index_time

end Andreev.OddPack
