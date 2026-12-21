import LaneSites

namespace Andreev.Bit

variable {d : ℕ}

theorem Lane.child_cell (a : Lane d) (l : 0 < a.h) (b : Bool) :
    (a.child l b).cell = a.cell.next b := by
  apply Prod.ext
  · apply Fin.ext
    have hh : a.h - 1 + 1 = a.h := by omega
    have hj : a.j / 2 / 4 = a.j / 4 / 2 := by omega
    have ht : a.h - 1 + 1 ≤ d := hh ▸ a.level
    have hv : a.v < 2 ^ (d - (a.h - 1 + 1)) := hh ▸ a.path
    change blockWord d (a.h - 1) (portPath a.v b) (a.j / 2 / 4) =
      (2 * blockWord d a.h a.v (a.j / 4) + b.toNat) % 2 ^ d
    simpa only [hh, hj] using (blockWord_shift ht hv (a.j / 4) b).symm
  · apply Fin.ext
    change (d - (a.h - 1)) % 64 = ((d - a.h) % 64 + 1) % 64
    have := a.level
    omega

theorem Lane.child_slot (a : Lane d) (l : 0 < a.h) (b : Bool) :
    (a.child l b).place.1.val = a.place.1.val + (if a.cell.2.val = 63 then 1 else 0) := by
  change (d - (a.h - 1)) / 64 = (d - a.h) / 64 + (if (d - a.h) % 64 = 63 then 1 else 0)
  have := a.level
  split <;> omega

theorem Lane.child_pin (a : Lane d) (l : 0 < a.h) (b : Bool) :
    (a.child l b).place.2.val = 2 * (a.j / 4 % 2) + a.place.2.val / 2 := by
  change a.j / 2 % 4 = 2 * (a.j / 4 % 2) + (a.j % 4) / 2
  omega

end Andreev.Bit

#print axioms Andreev.Bit.Lane.child_cell
#print axioms Andreev.Bit.Lane.child_slot
#print axioms Andreev.Bit.Lane.child_pin
