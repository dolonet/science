import TapDestTime
import CompactPanel
import SearchNumber

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}

theorem LayoutTime.fillTime (l : LayoutTime x s d) {p : ∀ i, Compact.Program (s i) (d i)}
    (setting : TestTime x (fun i => Compact.tapNumber (s i) (d i))
      (fun i j => p i j = true)) :
    TestTime x (fun i => (siteNumber (d i)).prod (Compact.wireNumber (d i)))
      (fun i aw => Compact.fill (p i) aw.1 aw.2 = true) := by
  have widths := l.siteSize.prod l.wireSize
  refine TestTime.build _ widths ?_
  intro J B _ y r aw env arg
  let pred (j : J) (tap : Compact.Tap (s (r j)) (d (r j))) :=
    Compact.dest (s (r j)) (d (r j)) tap = aw j ∧ p (r j) tap = true
  have count := l.tapSize.pull r env
  have dest := l.destTime.pull r env
  have setting := setting.pull r env
  have test : TestTime y (fun j => Compact.tapNumber (s (r j)) (d (r j))) pred := by
    refine TestTime.build pred count ?_
    intro J' B' _ y' r' tap env' arg'
    have mapped := (dest.pull r' env').apply ((widths.pull r env).pull r' env') arg'
    have same := mapped.eq (arg.pull r' env')
    exact same.truthAnd ((setting.pull r' env').apply arg')
  refine (test.any count).congr (fun _ => rfl) ?_
  intro j
  simp only [pred, Compact.fill, truthBit_iff]

end Andreev.Bit

#print axioms Andreev.Bit.LayoutTime.fillTime
