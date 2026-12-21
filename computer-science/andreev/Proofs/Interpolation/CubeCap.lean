import CeilTime
import WindowRoom

namespace Andreev.Bit

noncomputable def cubeCap (q : ℕ) := q - ⌈(q : ℝ)^(1/3 : ℝ)⌉₊

theorem cubeCap_below (q : ℕ) (hq : 0 < q) : cubeCap q < q := by
  have pos : 0 < (q : ℝ)^(1/3 : ℝ) := by positivity
  have := Nat.ceil_pos.mpr pos
  unfold cubeCap
  omega

#print axioms cubeCap
#print axioms cubeCap_below

end Andreev.Bit
