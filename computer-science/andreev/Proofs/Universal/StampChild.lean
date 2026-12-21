import PackPoints
import WordShift

namespace Andreev.Bit

open DG29.TraceControls

namespace BitFrame

variable {F : Type} [Field F] [Algebra Bit F] [CharP F 2] {m d : ℕ}

theorem stamp_child (e : BitFrame F m) (a : PackSite d) (b : Bool) :
    e.stamp (a.next b) false false =
      e.offset d (childOffset a b) - e.alpha * e.stamp a false false := by
  have shift := e.word_shift d a.1.val a.1.isLt b
  apply eq_sub_of_add_eq
  simp only [stamp, offset, PackSite.next, childOffset,
    show scalarBit false = 0 by rfl, zero_smul, add_zero]
  rw [eq_sub_of_add_eq shift.symm, CharTwo.sub_eq_add]
  linear_combination CharTwo.add_self_eq_zero (e.alpha * e.word d a.1.val)

theorem stamp_data (e : BitFrame F m) (a : PackSite d) :
    e.stamp a true false = e.alpha^(d+6) - e.stamp a false false := by
  rw [CharTwo.sub_eq_add]
  simp only [stamp, show scalarBit false = 0 by rfl, show scalarBit true = 1 by rfl,
    zero_smul, one_smul, add_zero]
  exact add_comm _ _

theorem stamp_check (e : BitFrame F m) (a : PackSite d) :
    e.stamp a true false = e.alpha^(d+7) - e.stamp a true true := by
  have marked : e.stamp a true true = e.stamp a true false + e.alpha^(d+7) := by
    simp only [stamp, show scalarBit false = 0 by rfl, show scalarBit true = 1 by rfl,
      zero_smul, one_smul, add_zero]
  rw [marked, CharTwo.sub_eq_add, ← add_assoc, add_comm (e.alpha^(d+7)),
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

end BitFrame

#print axioms Andreev.Bit.BitFrame.stamp_child
#print axioms Andreev.Bit.BitFrame.stamp_data
#print axioms Andreev.Bit.BitFrame.stamp_check

end Andreev.Bit
