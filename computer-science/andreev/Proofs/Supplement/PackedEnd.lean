import PackedPivot

namespace Andreev.SixCheck

/-- Only the square block of base checks is compared with the identity. -/
def squareBlock (w n M : ℕ) :=
  M &&& (packedLanes w n * packedLowMask n)

theorem squareBlock_correct {w n M : ℕ} (hw : 0 < w) (hn : n ≤ w)
    (test : squareBlock w n M = packedIdentity w n) {i : ℕ} (hi : i < n) :
    packedRow w M i % 2^n = 2^i := by
  have mask (k : ℕ) : packedRow w (packedLanes w n) k ≤ 1 := by
    rw [packedLanes_row hw]
    split <;> decide
  have low : packedLowMask n < 2^w := by
    rw [packedLowMask,Nat.one_shiftLeft]
    exact (Nat.sub_lt (Nat.two_pow_pos n) (by decide : 0 < 1)).trans_le
      (Nat.pow_le_pow_right (by decide) hn)
  have h := congrArg (fun u => packedRow w u i) test
  dsimp only [squareBlock] at h
  rw [packed_and,packedRow_product hw low mask,packedLanes_row hw,if_pos hi,one_mul,
    packedIdentity_row hn hi,packedLowMask,Nat.one_shiftLeft,Nat.and_pow_two_is_mod] at h
  exact h

theorem packed_tail (w n M j : ℕ) :
    packedRow w M (n+j) = packedRow w (M >>> (w*n)) j := by
  rw [packedRow_eq,packedRow_eq,Nat.shiftRight_eq_div_pow,Nat.pow_mul,Nat.div_div_eq_div_mul,
    Nat.pow_add]

#print axioms squareBlock_correct
#print axioms packed_tail

end Andreev.SixCheck
