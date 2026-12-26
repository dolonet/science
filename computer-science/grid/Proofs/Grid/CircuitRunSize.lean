import Grid.CircuitTapeReduction

/-! Digit counts use halving with a tail counter. This reads the
binary representation instead of evaluating Mathlib's recursive
bit decomposition on the numeric argument. -/
namespace Grid.CircuitRun

def countWidth (n c : ℕ) : ℕ :=
  if h : 0 < n then countWidth (n / 2) (c+1) else c
termination_by n
decreasing_by exact Nat.div_lt_self h (by decide)

theorem size_half {n : ℕ} (h : 0 < n) : n.size = (n/2).size+1 := by
  have he : Nat.bit n.bodd n.div2 = n := Nat.bit_decomp n
  have hn : Nat.bit n.bodd n.div2 ≠ 0 := by rw [he]; omega
  calc
    n.size = (Nat.bit n.bodd n.div2).size := congrArg Nat.size he.symm
    _ = n.div2.size+1 := Nat.size_bit hn
    _ = (n/2).size+1 := by rw [Nat.div2_val]

theorem countWidth_spec (n c : ℕ) : countWidth n c = c+n.size := by
  rw [countWidth]
  split
  · rename_i h
    rw [countWidth_spec (n/2) (c+1), size_half h]
    omega
  · rename_i h
    have hz : n = 0 := by omega
    rw [hz, Nat.size_zero, Nat.add_zero]
termination_by n
decreasing_by exact Nat.div_lt_self (by omega) (by decide)

def binarySize (n : ℕ) := countWidth n 0

@[simp] theorem binarySize_spec (n : ℕ) : binarySize n = n.size := by
  simp [binarySize, countWidth_spec]

theorem width_count_state {n c : ℕ} (j : ℕ) :
    (n / 2^j).size ≤ n.size ∧ j ≤ n.size → (c+j).size ≤ (c+n.size).size :=
  fun h => Nat.size_le_size (Nat.add_le_add_left h.2 c)

end Grid.CircuitRun
