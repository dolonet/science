import BlockWord
import LaneTime

namespace Andreev.Bit

abbrev PackSite (d : ℕ) := Fin (2^d) × Fin 64

def packSlots (d : ℕ) := d/64 + 1

abbrev PackIndex (d : ℕ) := Fin (packSlots d) × Fin 4

variable {d : ℕ}

def Lane.cell (a : Lane d) : PackSite d :=
  (⟨blockWord d a.h a.v (a.j/4),blockWord_lt a.level a.path _⟩,
   ⟨(d-a.h)%64, Nat.mod_lt _ (by decide)⟩)

def Lane.place (a : Lane d) : PackIndex d :=
  (⟨(d-a.h)/64,by unfold packSlots; omega⟩,⟨a.j%4,Nat.mod_lt _ (by decide)⟩)

def PackSite.next (p : PackSite d) (b : Bool) : PackSite d :=
  (⟨(2*p.1.val + b.toNat) % 2^d, Nat.mod_lt _ (by positivity)⟩,
   ⟨(p.2.val+1)%64, Nat.mod_lt _ (by decide)⟩)

def siteNumber (d : ℕ) : Numbering (PackSite d) :=
  (Numbering.fin (2^d)).prod (Numbering.fin 64)

def placeNumber (d : ℕ) : Numbering (PackIndex d) :=
  (Numbering.fin (packSlots d)).prod (Numbering.fin 4)

theorem packSlots_room (d : ℕ) : 32 * packSlots d + 5 ≤ d/2 + 37 := by
  unfold packSlots
  omega

#print axioms Lane.cell
#print axioms Lane.place
#print axioms PackSite.next
#print axioms packSlots_room

end Andreev.Bit
