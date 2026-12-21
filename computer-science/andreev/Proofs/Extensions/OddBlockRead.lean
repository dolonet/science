import OddTransfer
import OddMirror
import OddChildren

namespace Andreev.OddPack

open Andreev.Bit Andreev.Two Andreev.Two.Affine

variable {F : Type} [Field F] [DecidableEq F] {s d p : ℕ} [CharP F p]

theorem Layout.reads_block (g : Layout F p s d) (f : Place s d → F) (a : PackSite d) :
    g.reads f (.inr a) =
      f (.inr (a.next false)) + 2^(8 * packSlots d) * f (.inr (a.next true)) +
        2^(16 * packSlots d) * privateValue f a := by
  change g.reads f (block s d a) = _
  rw [reads, targetMap_active, g.neighbors_block, g.added_block, add_comm]
  rfl

#print axioms Layout.reads_block

end Andreev.OddPack
