import PackWeights
import StampChild

namespace Andreev.Bit

open DG29.TraceControls Andreev.Two Andreev.Two.Affine

variable {F : Type} [Field F] [Algebra Bit F] [DecidableEq F] [CharP F 2]
  {m s d : ℕ}

theorem BitFrame.added_block (e : BitFrame F m) (x : PackPoint s d ↪ F)
    (hx : ∀ i, x i = e.address i) (f : PackPoint s d → F) (a : PackSite d) :
    added x (blockPoint s d) e.alpha (e.offset d) e.childWeight f a =
      f (blockPoint s d (a.next false)) + e.alpha^(8 * packSlots d) *
        f (blockPoint s d (a.next true)) := by
  have atChild (b : Bool) :
      siteValue (finiteSites x) f
        (some (e.offset d (childOffset a b) - e.alpha * x (blockPoint s d a))) =
          f (blockPoint s d (a.next b)) := by
    have addressEq :
        e.offset d (childOffset a b) - e.alpha * x (blockPoint s d a) =
          x (blockPoint s d (a.next b)) := by
      rw [hx, hx]
      exact (e.stamp_child a b).symm
    rw [addressEq]
    exact siteValue_at (finiteSites x) f (blockPoint s d (a.next b))
  simp only [added, BitFrame.childWeight, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, one_mul, atChild]

#print axioms Andreev.Bit.BitFrame.added_block

end Andreev.Bit
