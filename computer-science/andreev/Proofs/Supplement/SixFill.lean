import SixPair

namespace Andreev.SixCheck.PairPlane

/-- Replicate a single bit across the first w lanes. -/
private def fillColumn (w : ℕ) (b : Bool) : ℕ := if b then 2 ^ w - 1 else 0

private def fillTen (w t offset : ℕ) : TenPlane :=
  let column := fun j => fillColumn w (t.testBit (offset + j))
  ⟨column 0, column 1, column 2, column 3, column 4,
   column 5, column 6, column 7, column 8, column 9⟩

/-- Put the same twenty-bit word in each of the first w lanes. -/
def fill (w t : ℕ) : PairPlane :=
  ⟨fillTen w t 0, fillTen w t 10⟩

private theorem fillColumn_bit (w i : ℕ) (hi : i < w) (b : Bool) :
    (fillColumn w b).testBit i = b := by
  cases b <;> simp [fillColumn, hi]

private theorem read_fillTen (w t offset i : ℕ) (hi : i < w) :
    (fillTen w t offset).read i = (t >>> offset) % 1024 := by
  apply Nat.eq_of_testBit_eq
  intro j
  have rhs : ((t >>> offset) % 1024).testBit j =
      (decide (j < 10) && t.testBit (offset + j)) := by
    change ((t >>> offset) % 2 ^ 10).testBit j = _
    rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]
  by_cases hj : j < 10
  · rw [TenPlane.read_bit, rhs]
    have hbit : decide (j < 10) = true := by simp [hj]
    rw [hbit, Bool.true_and]
    have hcol : (fillTen w t offset).col j = fillColumn w (t.testBit (offset + j)) := by
      interval_cases j <;> rfl
    rw [hcol, fillColumn_bit w i hi]
  · have hpow : 2 ^ 10 ≤ 2 ^ j :=
      Nat.pow_le_pow_of_le_right Nat.zero_lt_two (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le ((fillTen w t offset).read_lt i) hpow), rhs]
    simp [hj]

theorem read_fill (w t i : ℕ) (hi : i < w) (ht : t < 1048576) :
    (fill w t).read i = t := by
  simp only [read, fill, read_fillTen w t _ i hi, Nat.shiftRight_eq_div_pow, pow_zero,
    Nat.div_one]
  change t % 1024 + 1024 * ((t / 1024) % 1024) = t
  rw [Nat.mod_eq_of_lt (by omega : t / 1024 < 1024), Nat.add_comm, Nat.div_add_mod]

def mask (u : PairPlane) (m : ℕ) : PairPlane :=
  ⟨u.lo.mask m, u.hi.mask m⟩

theorem read_mask (u : PairPlane) (m i : ℕ) (h : m.testBit i = true) :
    (u.mask m).read i = u.read i := by
  simp [mask, read, TenPlane.read_mask, h]

def externalMask : ℕ := ((2 ^ 1180 - 1) <<< 620) ||| (1 <<< 1806)

theorem externalMask_bit (i : ℕ) (hi : 620 ≤ i ∧ i < 1800 ∨ i = 1806) :
    externalMask.testBit i = true := by
  rw [externalMask, Nat.testBit_or]
  rcases hi with ⟨hl, hu⟩ | rfl
  · have hs : i - 620 < 1180 := by omega
    have hbit : (((2 : ℕ) ^ 1180 - 1) <<< 620).testBit i = true := by
      rw [Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one]
      simp [hl, hs]
    rw [hbit, Bool.true_or]
  · have hbit : ((1 : ℕ) <<< 1806).testBit 1806 = true := by
      rw [Nat.testBit_shiftLeft]
      decide
    rw [hbit, Bool.or_true]

end Andreev.SixCheck.PairPlane

#print axioms Andreev.SixCheck.PairPlane.read_fill
#print axioms Andreev.SixCheck.PairPlane.read_mask
#print axioms Andreev.SixCheck.PairPlane.externalMask_bit
