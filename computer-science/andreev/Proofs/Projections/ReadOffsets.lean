import PlaceMap
import DigitSpill
import ExtraMaps

namespace Andreev.Direct

open Andreev.Bit DG29.TraceControls

abbrev Spill := Bool × Bool × Bool

variable {F : Type} [Field F] [Algebra Bit F] {m : ℕ}

noncomputable def localOffset (e : BitFrame F m) (d r : ℕ) (j : Fin 3) : F :=
  if j = 0 then 1 else if j = 1 then e.alpha^(d+r) else 1 + e.alpha^(d+r)

noncomputable def spillOffset (e : BitFrame F m) (d r : ℕ) (c : Spill) : F :=
  (1 + e.alpha) * e.alpha^(d+r+1) + scalarBit c.1 • (1 : F) +
    scalarBit c.2.1 • e.alpha^d + scalarBit c.2.2 • e.alpha^(d+r)

theorem spill_card : Fintype.card Spill = 8 := by simp [Spill]

#print axioms spill_card

end Andreev.Direct
