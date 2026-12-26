import Grid.CookCostSlotBits

/-! Explicit operand-width bounds for the bit kernels at the matching
table's point and slot call sites. -/
namespace Grid.Pipeline.Binary
open Complexity.ThreeSAT MatchCost Tripartite ThreeMatching

def matchingWordWidth (N : ℕ) : ℕ := 6*(maxVertices N+1)+4

private theorem bits_linear (n : ℕ) : n.bits.length ≤ n+1 := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr ((Nat.lt_succ_self n).trans_le
    ((Nat.le_succ (n+1)).trans (Estimates.twoPow (n+1))))

private theorem finite_bits {n : ℕ} (x : Fin n) : x.val.bits.length ≤ n :=
  (bits_linear x.val).trans x.isLt

private theorem inputVertices {bits : List Bool} {cs : List RawClause}
    (h : parseBits bits = some cs) :
    3*width (inputFormula cs) ≤ maxVertices bits.length := by
  have hn := input_length h
  have hk : cs.length ≤ bits.length := by omega
  have hp := width_bound (inputFormula cs)
  unfold maxVertices maxSide
  refine Nat.mul_le_mul_left 3 (hp.trans ?_)
  gcongr

theorem point_input_cost {bits : List Bool} {cs : List RawClause}
    (h : parseBits bits = some cs)
    (v : Fin (3*width (inputFormula cs))) (j : Slots (3*width (inputFormula cs))) :
    (blockPointBits (width (inputFormula cs)).bits v.val.bits
      j.1.val.bits j.2.1.val.bits j.2.2).visits ≤ 3*wordPrice (matchingWordWidth bits.length)+3 := by
  have hv := inputVertices h
  have hl := Nat.log2_le_self (3*width (inputFormula cs))
  apply blockPointBits_visits
  · have hs := bits_linear (width (inputFormula cs))
    unfold matchingWordWidth
    omega
  · have hs := finite_bits v
    unfold matchingWordWidth
    omega
  · have hs := finite_bits j.1
    unfold matchingWordWidth
    omega
  · have hs := finite_bits j.2.1
    unfold codeWidth at hs
    unfold matchingWordWidth
    omega

theorem slot_input_cost {bits : List Bool} {cs : List RawClause}
    (h : parseBits bits = some cs)
    (row : Fin (2^(outputWidth (3*width (inputFormula cs))+2)))
    (j : Slots (3*width (inputFormula cs))) :
    (innerSlotBit row.val.bits (codeWidth (3*width (inputFormula cs))).bits
      j.1.val.bits j.2.1.val.bits j.2.2).visits ≤ slotBitPrice (matchingWordWidth bits.length) := by
  have hv := inputVertices h
  have hl := Nat.log2_le_self (3*width (inputFormula cs))
  apply innerSlotBit_visits
  · have hs : row.val.bits.length ≤ outputWidth (3*width (inputFormula cs))+2 := by
      rw [Nat.size_eq_bits_len]
      exact Nat.size_le.mpr row.isLt
    unfold outputWidth codeWidth at hs
    unfold matchingWordWidth
    omega
  · have hs := bits_linear (codeWidth (3*width (inputFormula cs)))
    unfold codeWidth at hs ⊢
    unfold matchingWordWidth
    omega
  · have hs := finite_bits j.1
    unfold matchingWordWidth
    omega
  · have hs := finite_bits j.2.1
    unfold codeWidth at hs
    unfold matchingWordWidth
    omega

end Grid.Pipeline.Binary
