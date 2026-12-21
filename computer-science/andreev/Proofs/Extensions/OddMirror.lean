import OddWeights

namespace Andreev.OddPack

open Andreev.Bit Andreev.Two Andreev.Two.Affine

variable {F : Type} [Field F] {s d p : ℕ} [CharP F p] [DecidableEq F]

theorem Layout.neighbors_block (g : Layout F p s d) (f : Place s d → F) (a : PackSite d) :
    neighbors (finiteSites g.embed) (mirror g.H) privateWeight f (block s d a) =
      2^(16 * packSlots d) * privateValue f a := by
  have separate := reflected_ne g.axis g.hH g.room a
  have loc := location_injective g.axis g.hH g.size g.small g.room
  rw [neighbors_apply, Fintype.sum_unique]
  change 2^(16 * packSlots d) *
      siteValue (finiteSites g.embed) f
        ((slide (3*(start g.H : F) - 1)).act (some (location g.H g.θ a))) = _
  rw [slide_act _ _ (separate a)]
  congr 1
  unfold siteValue privateValue
  rw [Fintype.sum_sum_type]
  have privateMatch (j : Fin s) :
      3*(start g.H : F) - 1 - location g.H g.θ a =
        3*(start g.H : F) - 1 - location g.H g.θ (rootSite d j.val) ↔
      rootSite d j.val = a := by
    rw [sub_right_inj, loc.eq_iff, eq_comm]
  simp [finiteSites, Layout.embed, address, privateMatch, separate]

#print axioms Andreev.OddPack.Layout.neighbors_block

end Andreev.OddPack
