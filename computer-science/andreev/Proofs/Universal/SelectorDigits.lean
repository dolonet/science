import WritePanel
import RecordTime
import SlotTime
import TruthTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A} {s d : I → ℕ}
  {σ : ∀ i, Setting (s i) (d i)}

/-- Read both selector digits from the program table and pack them by site. -/
theorem LayoutTime.selectorDigits (layout : LayoutTime x s d)
    (setting : TestTime x (fun i => programNumber (s i) (d i))
      (fun i j => σ i (slot (s i) (d i) j) = true)) (hi : Bool) :
    TestTime x (fun i => recordNumber (d i))
      (fun i p => packSignals (returnDigit (σ i) hi) (sendDigit (σ i) hi)
        p.1 p.2.1 p.2.2 = true) := by
  refine packSignals_time layout.depth layout.width
    (TestTime.build _ layout.lanes ?_) (TestTime.build _ layout.lanes ?_)
  · intro J B _ y r a env arg
    exact (setting.pull r env).apply ((layout.pull r env).ret arg hi)
  · intro J B _ y r a env arg
    have t := layout.pull r env
    have positive := (WordTime.fixed y (marks 0)).lt (arg.height t.width)
    refine positive.ofDecide.truthCases ?_ ?_
    · let f : {j // 0 < (a j).h} → J := Subtype.val
      have parity := ((arg.position t.width).mod (WordTime.fixed y (marks 2))).equal
        (WordTime.fixed y (marks 1))
      refine (parity.reindex f).ofDecide.truthCases ?_ ?_
      · let g := f ∘ (Subtype.val : {j // (a (f j)).j % 2 = 1} → _)
        have child := ValueTime.child (arg.reindex g) (t.reindex g).width
          (fun j => j.val.property) true
        have restricted := setting.pull (r ∘ g) (env.reindex g)
        refine (restricted.apply ((t.reindex g).send child hi)).congr
          (fun _ => rfl) ?_
        intro j
        simp [g, f, sendDigit, j.val.property, j.property]
      · let g := f ∘ (Subtype.val : {j // ¬ (a (f j)).j % 2 = 1} → _)
        have child := ValueTime.child (arg.reindex g) (t.reindex g).width
          (fun j => j.val.property) false
        have restricted := setting.pull (r ∘ g) (env.reindex g)
        refine (restricted.apply ((t.reindex g).send child hi)).congr
          (fun _ => rfl) ?_
        intro j
        simp [g, f, sendDigit, j.val.property, j.property]
    · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
      intro j
      simp [sendDigit, j.property, Bool.eq_false_iff, truthBit_iff]

#print axioms Andreev.Bit.LayoutTime.selectorDigits

end Andreev.Bit
