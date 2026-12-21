import OddWeights

namespace Andreev.OddPack

open Andreev.Bit Andreev.Two Andreev.Two.Affine

variable {F : Type} [Field F] {s d p : ℕ} [CharP F p] [DecidableEq F]

theorem Layout.added_block (g : Layout F p s d) (f : Place s d → F) (a : PackSite d) :
    added g.embed (block s d) (-2) (offset g.H g.T g.θ) (childWeight g.H) f a =
      f (block s d (a.next false)) + 2^(8 * packSlots d) * f (block s d (a.next true)) := by
  have atChild (b : Bool) :
      siteValue (finiteSites g.embed) f
        (some (offset g.H g.T g.θ (shiftIndex g.H a b) - (-2 : F) * g.embed (block s d a))) =
          f (block s d (a.next b)) := by
    have addressEq :
        offset g.H g.T g.θ (shiftIndex g.H a b) - (-2 : F) * g.embed (block s d a) =
          g.embed (block s d (a.next b)) := by
      change _ - (-2 : F) * location g.H g.θ a = location g.H g.θ (a.next b)
      rw [child_shift g.hH g.hT g.size]
      ring
    rw [addressEq]
    exact siteValue_at (finiteSites g.embed) f (block s d (a.next b))
  simp only [added, childWeight, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul, atChild]

#print axioms Andreev.OddPack.Layout.added_block

end Andreev.OddPack
