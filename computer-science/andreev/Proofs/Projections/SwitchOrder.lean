import SwitchMaps

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

/-- The table is built before either map receives the program.
Its first b pairs of lists are switches. -/
structure SwitchOrder (w : Construction) : Prop where
  build : OrderTime (fun i => Q i.f) SwitchInput.word
    (fun i => i.base.output (w i.base))
  forward : OrderTime (fun z => Q z.1.f) SwitchAccept.word
    (fun z => bitTape (index z.1.f z.1.monic)
      (forwardPoly ((w z.1.base).programmed z.2.1) z.2.2))
  inverse : OrderTime (fun z => Q z.1.f) (@SwitchFit.word w)
    (fun z => List.ofFn (((w z.1.base).programmed z.2.1).equiv z.2.2).val)

theorem switch_order : ∃ w : Construction, RepresentationTime id w ∧ SwitchOrder w := by
  obtain ⟨w,h,_,_⟩ := prescribed_time
  exact ⟨w, h, h.switchTable.orderTime 21 SwitchInput.word_length,
    h.switchForward.orderTime 22 SwitchAccept.word_length,
    h.switchInverse.orderTime 23 SwitchFit.word_length⟩

#print axioms SwitchOrder
#print axioms switch_order

end Andreev.Bit
