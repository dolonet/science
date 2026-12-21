import OddBlockAddress
import CarryStep

namespace Andreev.OddPack

open Andreev.Bit

def offset {F : Type} [Field F] (H T : ℕ) (θ : F) (i : Offset) : F :=
  match i with
  | (t, top, j, carry) =>
    -(start H : F) + (H : F) * (((t.val + 1) % 64 : ℕ) - 2 * (t.val : F) - carry.val)
      + j.toNat + θ * ((carry.val : F) - (T : F) * top.val)

def shiftIndex {d : ℕ} (H : ℕ) (u : PackSite d) (b : Bool) : Offset :=
  (u.2, ⟨((2 * u.1.val + b.toNat) / 2^d) % 2, Nat.mod_lt _ (by decide)⟩, b,
    ⟨((2 * (u.1.val % H) + b.toNat) / H) % 2, Nat.mod_lt _ (by decide)⟩)

theorem child_shift {F : Type} [Field F] {H T d : ℕ} (hH : 0 < H) (hT : 0 < T)
    (size : 2^d = H*T) (θ : F) (u : PackSite d) (b : Bool) :
    location H θ (u.next b) = 2*location H θ u + offset H T θ (shiftIndex H u b) := by
  have hv : u.1.val < H*T := size ▸ u.1.isLt
  have hj : b.toNat < 2 := by cases b <;> decide
  obtain ⟨hk, hu, low, high⟩ := carry_step hH hT hv hj
  rw [← size] at hu low high
  have lowF := congrArg (fun n : ℕ => (n : F)) low
  have highF := congrArg (fun n : ℕ => (n : F)) high
  push_cast at lowF highF
  unfold location coord offset shiftIndex PackSite.next
  dsimp only
  rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hk]
  push_cast
  linear_combination lowF + θ * highF

#print axioms Andreev.OddPack.offset
#print axioms Andreev.OddPack.shiftIndex
#print axioms Andreev.OddPack.child_shift

end Andreev.OddPack
