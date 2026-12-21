import RotatedShift
import SortSchedule

namespace Andreev.Direct

def firstIndex (j i : ℕ) := 2^(j+1) * (i / 2^(j+1)) + i % 2^j
def secondIndex (j i : ℕ) := firstIndex j i + 2^j
def descending (h j i : ℕ) := direction h (j+1) (i / 2^(j+1))
def minIndex (h j i : ℕ) := if descending h j i then secondIndex j i else firstIndex j i
def maxIndex (h j i : ℕ) := if descending h j i then firstIndex j i else secondIndex j i

theorem pair_options (h j i : ℕ) :
    (minIndex h j i = firstIndex j i ∧ maxIndex h j i = secondIndex j i) ∨
    (minIndex h j i = secondIndex j i ∧ maxIndex h j i = firstIndex j i) := by
  unfold minIndex maxIndex
  split <;> simp

theorem pair_bound {d j i : ℕ} (hj : j < d) (hi : i < 2^d) (h : ℕ) :
    minIndex h j i < 2^d ∧ maxIndex h j i < 2^d := by
  have raw : firstIndex j i < 2^d ∧ secondIndex j i < 2^d := by
    simpa only [firstIndex,secondIndex,Nat.add_assoc] using compare_indices_lt hj hi
  rcases pair_options h j i with ⟨l,r⟩ | ⟨l,r⟩ <;> rw [l,r] <;> tauto

#print axioms pair_options
#print axioms pair_bound

end Andreev.Direct
