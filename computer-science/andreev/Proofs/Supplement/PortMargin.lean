import TimedPlacement

namespace Andreev.Bit

open Andreev.Routing

theorem port_margin {V E : Type} [Fintype V] [Fintype E] {q k n : ℕ}
    (bound : n ≤ Fintype.card (Port E) * (2 * (34 * (Nat.log 2 q + 1) + 1)))
    (room : 1000000 * (Fintype.card V + Fintype.card E + 1) * (Nat.log 2 q + 1) *
      Nat.log 2 q + k ≤ q) :
    64 * n * Nat.log 2 q + k ≤ q := by
  let L := Nat.log 2 q + 1
  let N := Fintype.card V + Fintype.card E + 1
  change n ≤ Fintype.card (Port E) * (2 * (34 * L + 1)) at bound
  change 1000000 * N * L * Nat.log 2 q + k ≤ q at room
  have ports : Fintype.card (Port E) = 3 * Fintype.card E := by
    simp [Port]
    omega
  have count : Fintype.card (Port E) ≤ 3 * N := by
    rw [ports]
    dsimp [N]
    omega
  have width : 34 * L + 1 ≤ 35 * L := by
    dsimp [L]
    omega
  have capacity : 64 * n ≤ 1000000 * N * L := calc
    _ ≤ 64 * ((3 * N) * (2 * (35 * L))) :=
      Nat.mul_le_mul_left 64 (bound.trans (Nat.mul_le_mul count (Nat.mul_le_mul_left 2 width)))
    _ ≤ _ := by nlinarith only
  exact (Nat.add_le_add_right (Nat.mul_le_mul_right _ capacity) k).trans room

#print axioms Andreev.Bit.port_margin

end Andreev.Bit
