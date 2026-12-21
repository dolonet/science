import ShiftOrbit

namespace Andreev.Direct

def slot (d t k : ℕ) := (k + d - t%d) % d

def rotated (d t i : ℕ) : Bits d := fun k => i.testBit (slot d t k.val)

theorem slot_zero {d : ℕ} (k : Fin d) : slot d 0 k.val = k.val := by
  simp [slot, Nat.add_mod_right, Nat.mod_eq_of_lt k.isLt]

#print axioms slot_zero

end Andreev.Direct
