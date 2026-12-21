import CompactSlots

namespace Andreev.Bit.Compact

def tapNumber (s d : ℕ) : Numbering (Tap s d) :=
  let word := Numbering.fin (2^d)
  let a := (Numbering.fin d).prod word
  let c := Numbering.bool
  (a.prod (Numbering.fin 6)).sum
    ((a.prod (c.prod ((Numbering.fin 2).prod c))).sum
      ((word.prod (Numbering.fin 5)).sum
        (((Numbering.fin (s+1)).prod (c.prod c)).sum ((Numbering.fin s).prod c))))

theorem tap_count (s d : ℕ) :
    (tapNumber s d).size = (14*d+5)*2^d + 4*(s+1) + 2*s := by
  rw [← switches]
  exact ((Fintype.card_congr (tapNumber s d).elem.symm).trans (Fintype.card_fin _)).symm

#print axioms tapNumber
#print axioms tap_count

end Andreev.Bit.Compact
