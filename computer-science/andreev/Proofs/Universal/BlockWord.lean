import ReverseBlock
import LocalRoute

namespace Andreev.Bit

variable {d h v i : ℕ}

/-- High bits contain the reversed block number, low bits the path. -/
def blockWord (d h v i : ℕ) := 2^(d-h) * reverseBlock h i + v

theorem blockWord_lt (ht : h ≤ d) (vt : v < 2^(d-h)) (i : ℕ) :
    blockWord d h v i < 2^d := by
  calc
    _ < 2^(d-h) * (reverseBlock h i + 1) := by
      rw [mul_add,mul_one]
      exact Nat.add_lt_add_left vt _
    _ ≤ 2^(d-h) * 2^h := Nat.mul_le_mul_left _ (reverseBlock_lt h i)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel ht]

theorem blockWord_child (ht : h+1 ≤ d) (v i : ℕ) (b : Bool) :
    2 * blockWord d (h+1) v i + b.toNat =
      2^d * (i % 2) + blockWord d h (portPath v b) (i / 2) := by
  have he : 2^(d-h) = 2 * 2^(d-(h+1)) := by
    rw [show d-h = d-(h+1)+1 by omega, pow_succ, Nat.mul_comm]
  have hp : 2 * 2^(d-(h+1)) * 2^h = 2^d := by rw [← he, ← pow_add,Nat.sub_add_cancel (by omega)]
  simp only [blockWord,reverseBlock,portPath,he]
  rw [← hp]
  ring

theorem blockWord_shift (ht : h+1 ≤ d) (vt : v < 2^(d-(h+1))) (i : ℕ) (b : Bool) :
    (2 * blockWord d (h+1) v i + b.toNat) % 2^d =
      blockWord d h (portPath v b) (i/2) := by
  rw [blockWord_child ht, Nat.mul_add_mod, Nat.mod_eq_of_lt
    (blockWord_lt (Nat.le_of_succ_le ht) (portPath_valid ht vt b) _)]

#print axioms blockWord_lt
#print axioms blockWord_child
#print axioms blockWord_shift

end Andreev.Bit
