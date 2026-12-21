import WidthCode

namespace Andreev.Bit

/-- Reverse the low h bits of the block index. -/
def reverseBlock : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, i => 2^h * (i % 2) + reverseBlock h (i / 2)

theorem reverseBlock_lt (h i : ℕ) : reverseBlock h i < 2 ^ h := by
  induction h generalizing i with
  | zero => simp [reverseBlock]
  | succ h ih =>
    rw [reverseBlock,pow_succ]
    have := ih (i/2)
    rcases (by omega : i % 2 = 0 ∨ i % 2 = 1) with hi|hi
    · rw [hi,mul_zero]
      omega
    · rw [hi,mul_one]
      omega

#print axioms reverseBlock_lt

end Andreev.Bit
