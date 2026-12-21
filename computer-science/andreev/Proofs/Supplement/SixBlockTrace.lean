import SixAbsolute
import SixReadout
import SixPair
import PackedProduct

namespace Andreev.SixCheck

private theorem append_lt {lo hi w v : ℕ} (hlo : lo < 2 ^ w) (hhi : hi < 2 ^ v) :
    lo + (hi <<< w) < 2 ^ (w + v) := by
  rw [Nat.shiftLeft_eq, pow_add, mul_comm (2 ^ w)]
  have h := Nat.mul_le_mul_right (2 ^ w) (Nat.lt_iff_add_one_le.mp hhi)
  rw [Nat.add_mul, one_mul] at h
  omega

private theorem append_bit {lo hi w : ℕ} (hlo : lo < 2 ^ w) (k : ℕ) :
    (lo + (hi <<< w)).testBit k =
      if k < w then lo.testBit k else hi.testBit (k - w) := by
  rw [Nat.shiftLeft_eq, add_comm, mul_comm hi, Nat.testBit_mul_pow_two_add _ hlo]

private theorem masked_mod (w n : ℕ) :
    n &&& packedLowMask w = n % 2 ^ w := by
  simp only [packedLowMask, Nat.one_shiftLeft, Nat.and_pow_two_is_mod]

private theorem row_bit (w M j : ℕ) {i : ℕ} (hi : i < w) :
    (packedRow w M j).testBit i = M.testBit (w * j + i) := by
  simp only [packedRow, masked_mod, Nat.testBit_mod_two_pow, hi, decide_True, Bool.true_and,
    Nat.testBit_shiftRight]

namespace TenPlane

private def traceCols (w : ℕ) : ℕ → TenPlane → ℕ
  | 0, _ => 0
  | n + 1, u => (u.b7 &&& packedLowMask w) + (traceCols w n u.xt <<< w)

/-- Pack ten successive trace columns, starting at the least significant column. -/
def traceBlock (w : ℕ) (u : TenPlane) : ℕ := traceCols w 10 u

private theorem traceCols_lt (w n : ℕ) (u : TenPlane) :
    traceCols w n u < 2 ^ (w * n) := by
  induction n generalizing u with
  | zero => simp [traceCols]
  | succ n ih =>
    rw [traceCols, Nat.mul_succ, Nat.add_comm (w * n), masked_mod]
    exact append_lt (Nat.mod_lt _ (Nat.two_pow_pos w)) (ih u.xt)

theorem traceBlock_lt (w : ℕ) (u : TenPlane) :
    traceBlock w u < 2 ^ (w * 10) :=
  traceCols_lt w 10 u

variable {K : Type*} [Field K] [CharP K 2]

private theorem traceCols_bit (a : K) (ha : a ^ 10 = a ^ 3 + 1) (u : TenPlane)
    {w i : ℕ} (hi : i < w) (n j : ℕ) (hj : j < n) :
    (if (traceCols w n u).testBit (w * j + i) then 1 else 0) =
      tr10 (fval a (u.read i) * a ^ j) := by
  induction n generalizing u j with
  | zero => omega
  | succ n ih =>
    rw [traceCols, masked_mod, append_bit (Nat.mod_lt _ (Nat.two_pow_pos w))]
    cases j with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, hi, if_pos, Nat.testBit_mod_two_pow, decide_True,
        Bool.true_and, pow_zero, mul_one, tr10_fval a ha, read_bit]
      rfl
    | succ j =>
      rw [Nat.mul_succ]
      have h : ¬ w * j + w + i < w :=
        Nat.not_lt_of_ge ((Nat.le_add_left w (w * j)).trans (Nat.le_add_right _ i))
      rw [if_neg h, show w * j + w + i - w = w * j + i by omega,
        ih u.xt j (by omega), fval_xt a ha, pow_succ']
      congr 1
      ac_rfl

end TenPlane

namespace PairPlane

/-- Pack the trace of the product with each of the twenty basis elements. -/
def traceBlock (w : ℕ) (u : PairPlane) : ℕ :=
  TenPlane.traceBlock w u.hi + (TenPlane.traceBlock w (u.lo.add u.hi) <<< (w * 10))

theorem traceBlock_lt (w : ℕ) (u : PairPlane) : traceBlock w u < 2 ^ (w * 20) := by
  rw [traceBlock, show 20 = 10 + 10 by decide, Nat.mul_add]
  exact append_lt (TenPlane.traceBlock_lt w u.hi) (TenPlane.traceBlock_lt w (u.lo.add u.hi))

variable {K : Type*} [Field K] [CharP K 2]

theorem traceBlock_bit (a b : K) (ha : a ^ 10 = a ^ 3 + 1) (hb : b ^ 2 + b = a ^ 7)
    (u : PairPlane) {w i j : ℕ} (hi : i < w) (hj : j < 20) :
    liftBit (wt (packedRow w (traceBlock w u) j) i) =
      absTr (kval a b (u.read i) * basisBit a b j) := by
  have lift_wt (r : ℕ) : liftBit (wt r i) = (if r.testBit i then (1 : K) else 0) := by
    cases h : r.testBit i <;> simp [wt, h]
  rw [lift_wt, row_bit _ _ _ hi, traceBlock, append_bit (TenPlane.traceBlock_lt w u.hi), val]
  by_cases h : j < 10
  · have hpos : w * j + i < w * 10 := by
      have hle := Nat.mul_le_mul_left w (show j + 1 ≤ 10 by omega)
      rw [Nat.mul_succ] at hle
      omega
    rw [if_pos hpos, absTr_basis_low a b ha hb _ _ _ h]
    exact TenPlane.traceCols_bit a ha u.hi hi 10 j h
  · obtain ⟨k, rfl⟩ : ∃ k, j = 10 + k := ⟨j - 10, by omega⟩
    rw [Nat.mul_add]
    have hpos : ¬ w * 10 + w * k + i < w * 10 :=
      Nat.not_lt_of_ge ((Nat.le_add_right _ (w * k)).trans (Nat.le_add_right _ i))
    rw [if_neg hpos, show w * 10 + w * k + i - w * 10 = w * k + i by omega,
      TenPlane.traceBlock, TenPlane.traceCols_bit a ha (u.lo.add u.hi) hi 10 k (by omega),
      TenPlane.fval_add, absTr_basis_high a b ha hb]

end PairPlane

end Andreev.SixCheck

#print axioms Andreev.SixCheck.TenPlane.traceBlock
#print axioms Andreev.SixCheck.TenPlane.traceBlock_lt
#print axioms Andreev.SixCheck.PairPlane.traceBlock
#print axioms Andreev.SixCheck.PairPlane.traceBlock_lt
#print axioms Andreev.SixCheck.PairPlane.traceBlock_bit
