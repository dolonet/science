import SampleImages
import CharNormalize

namespace Andreev.SampleField

open Andreev.Bit Polynomial

local instance (a : F) : Decidable (Cube a) :=
  inferInstanceAs (Decidable (∃ y : F, a = y ^ 3))

theorem exists_normalized_character :
    ∃ χ : Fˣ →* Multiplicative (ZMod 3), Dickson.Kernel χ ∧ charValue χ 3 = 1 := by
  have hdiv : 3 ∣ Fintype.card F - 1 := by rw [ZMod.card]; decide
  exact normalize_cubic hdiv 3 (by decide)

variable {χ : Fˣ →* Multiplicative (ZMod 3)}
variable (ker : Dickson.Kernel χ) (anchor : charValue χ 3 = 1)

/-- The columns of the two cubic factors on the three comparison rows. -/
theorem character_columns :
    (charValue χ (H.eval 3), charValue χ (H.eval 15), charValue χ (H.eval 10)) =
      (0, 0, 1) ∧
    (charValue χ (G.eval 3), charValue χ (G.eval 15), charValue χ (G.eval 10)) =
      (0, 2, 2) := by
  simp only [eval_H, eval_G, charValue_formula ker anchor]
  decide

/-- Labels of the three possible normalized factors on row 27. -/
theorem character_table :
    (charValue χ 3, charValue χ 5, charValue χ 8) = (1, -1, 0) := by
  simp only [anchor, charValue_formula ker anchor (5 : F), charValue_formula ker anchor (8 : F)]
  decide

theorem character_twelve_nonzero : charValue χ 12 ≠ 0 := by
  rw [charValue_formula ker anchor]
  decide

theorem character_neg_anchor : charValue χ (-3) = charValue χ 3 := by
  rw [anchor, charValue_formula ker anchor]
  decide

#print axioms Andreev.SampleField.exists_normalized_character
#print axioms Andreev.SampleField.character_columns
#print axioms Andreev.SampleField.character_table
#print axioms Andreev.SampleField.character_twelve_nonzero
#print axioms Andreev.SampleField.character_neg_anchor

end Andreev.SampleField
