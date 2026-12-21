import FullBit
import FullFive

namespace Andreev.FullRows

open Andreev.Projection

/-- Neither bit can be read from any one row, for any bijective labeling. -/
theorem no_labeling (t : ZMod 5)
    (e : {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f} ≃ Bool × Bool)
    (x : ZMod 5) (i : Bool) :
    ¬ ∃ read : ZMod 5 → Bool, ∀ f : {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f},
      read (f.val.val.eval x) = bitAt i (e f) := by
  exact three_prevent (fun f : {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f} =>
    f.val.val.eval x) (five_row_triple t x) e i

#print axioms Andreev.FullRows.no_labeling

end Andreev.FullRows
