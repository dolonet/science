import RotatedWord
import SortClock

namespace Andreev.Direct

private theorem slot_cases {d t k : ℕ} (hk : k < d) :
    slot d t k = if k < t % d then k + d - t % d else k - t % d := by
  unfold slot
  split
  · exact Nat.mod_eq_of_lt (by omega)
  · rw [show k + d - t % d = (k - t % d) + d by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem slot_injective {d : ℕ} (t : ℕ) :
    Function.Injective (fun k : Fin d => slot d t k.val) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  have hr := Nat.mod_lt t (Nat.zero_lt_of_lt hi)
  change slot d t i.val = slot d t j.val at h
  rw [slot_cases hi, slot_cases hj] at h
  split at h <;> split at h <;> omega

private theorem next_mod (d t : ℕ) :
    (t + 1) % d = (t % d + 1) % d := by
  simp only [Nat.add_mod t 1 d, Nat.add_mod (t % d) 1 d, Nat.mod_mod]

theorem slot_step {d : ℕ} (t : ℕ) (i j : Fin d) (h : j.val = i.val + 1) :
    slot d (t + 1) j.val = slot d t i.val := by
  have hr := Nat.mod_lt t (Nat.zero_lt_of_lt i.isLt)
  unfold slot
  rw [next_mod d t]
  by_cases hw : t % d + 1 = d
  · rw [hw, Nat.mod_self]
    have hn : i.val + d - t % d = j.val := by omega
    rw [hn, Nat.sub_zero, Nat.add_mod_right]
  · rw [Nat.mod_eq_of_lt (show t % d + 1 < d by omega)]
    congr 1
    omega

theorem slot_low {d : ℕ} (hd : 0 < d) (t : ℕ) :
    slot d (t + 1) 0 = levelAt d t := by
  have hr := Nat.mod_lt t hd
  unfold slot levelAt
  rw [next_mod d t]
  by_cases hw : t % d + 1 = d
  · rw [hw, Nat.mod_self, Nat.zero_add, Nat.sub_zero, Nat.mod_self]
    omega
  · rw [Nat.mod_eq_of_lt (show t % d + 1 < d by omega)]
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

#print axioms Andreev.Direct.slot_injective
#print axioms Andreev.Direct.slot_step
#print axioms Andreev.Direct.slot_low

end Andreev.Direct
