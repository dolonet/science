import PackedRank
import Mathlib.Algebra.GeomSum

namespace Andreev.SixCheck

private theorem packedLanes_eq_sum {w : ℕ} (hw : 0 < w) (n : ℕ) :
    packedLanes w n = ∑ j ∈ Finset.range n, (2 ^ w) ^ j := by
  have hbase := Nat.succ_le_of_lt (Nat.one_lt_two_pow (Nat.ne_of_gt hw))
  simpa only [packedLanes, packedLowMask, Nat.one_shiftLeft, Nat.pow_mul] using
    (Nat.geomSum_eq hbase n).symm

private theorem packedLanes_succ {w : ℕ} (hw : 0 < w) (n : ℕ) :
    packedLanes w (n + 1) = 2 ^ w * packedLanes w n + 1 := by
  rw [packedLanes_eq_sum hw (n + 1), packedLanes_eq_sum hw n, Finset.sum_range_succ']
  simp only [Nat.pow_zero, Nat.pow_succ', Finset.mul_sum]

private theorem packedLanes_testBit {w : ℕ} (hw : 0 < w) (n k : ℕ) :
    (packedLanes w n).testBit k = true ↔ ∃ j < n, k = w * j := by
  have hbase := Nat.one_lt_two_pow (Nat.ne_of_gt hw)
  induction n generalizing k with
  | zero => simp [packedLanes, packedLowMask]
  | succ n ih =>
    rw [packedLanes_succ hw n, Nat.testBit_mul_pow_two_add _ hbase]
    by_cases hk : k < w
    · rw [if_pos hk]
      change (2 ^ 0 : ℕ).testBit k = true ↔ _
      rw [Nat.testBit_two_pow]
      constructor
      · rintro rfl
        exact ⟨0, Nat.zero_lt_succ _, by simp⟩
      · rintro ⟨_ | j, _, hj⟩
        · simpa [eq_comm] using hj
        · have hle : w ≤ w * j.succ := Nat.le_mul_of_pos_right w (Nat.zero_lt_succ j)
          rw [hj] at hk
          exact (Nat.not_lt_of_ge hle hk).elim
    · rw [if_neg hk]
      constructor
      · intro h
        obtain ⟨j, hj, hk'⟩ := (ih (k - w)).mp h
        exact ⟨j + 1, by omega, by rw [Nat.mul_succ]; omega⟩
      · rintro ⟨_ | j, hj, hk'⟩
        · simp at hk'
          omega
        · rw [Nat.mul_succ] at hk'
          exact (ih (k - w)).mpr ⟨j, by omega, by omega⟩

private theorem packedRow_testBit (w M i k : ℕ) :
    (packedRow w M i).testBit k = true ↔ k < w ∧ M.testBit (w * i + k) = true := by
  simp [packedRow, packedLowMask, Nat.one_shiftLeft, and_comm]

private theorem packedIndex_eq {w i j k l : ℕ} (hw : 0 < w) (hk : k < w) (hl : l < w)
    (h : w * i + k = w * j + l) : i = j ∧ k = l := by
  have hij := congrArg (· / w) h
  simp only [Nat.mul_add_div hw, Nat.div_eq_of_lt hk, Nat.div_eq_of_lt hl, Nat.add_zero] at hij
  exact ⟨hij, by simpa [hij] using h⟩

theorem packedLanes_row {w : ℕ} (hw : 0 < w) (n i : ℕ) :
    packedRow w (packedLanes w n) i = if i < n then 1 else 0 := by
  have hbit (k : ℕ) :
      (packedRow w (packedLanes w n) i).testBit k = true ↔ i < n ∧ 0 = k := by
    rw [packedRow_testBit, packedLanes_testBit hw]
    constructor
    · rintro ⟨hk, j, hj, h⟩
      obtain ⟨rfl, hzero⟩ := packedIndex_eq hw hk hw (l := 0) (by simpa using h)
      exact ⟨hj, hzero.symm⟩
    · rintro ⟨hi, rfl⟩
      exact ⟨hw, i, hi, by simp⟩
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [hbit]
  by_cases hi : i < n
  · rw [if_pos hi]
    change _ ↔ (2 ^ 0 : ℕ).testBit k = true
    rw [Nat.testBit_two_pow]
    simp [hi]
  · simp [hi]

/-- The diagonal bit in row `i` has absolute position `w * i + i`. -/
theorem packedIdentity_row {w n i : ℕ} (hn : n ≤ w) (hi : i < n) :
    packedRow w (packedIdentity w n) i = 2 ^ i := by
  have hw : 0 < w := by omega
  apply Nat.eq_of_testBit_eq
  intro k
  apply Bool.eq_iff_iff.mpr
  rw [packedIdentity, packedRow_testBit, packedLanes_testBit (Nat.zero_lt_succ w),
    Nat.testBit_two_pow]
  constructor
  · rintro ⟨hk, j, hj, h⟩
    rw [Nat.succ_mul] at h
    obtain ⟨rfl, hki⟩ := packedIndex_eq hw hk (by omega) h
    exact hki.symm
  · rintro rfl
    exact ⟨by omega, i, hi, by rw [Nat.succ_mul]⟩

#print axioms Andreev.SixCheck.packedLanes_row
#print axioms Andreev.SixCheck.packedIdentity_row

end Andreev.SixCheck
