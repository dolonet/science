import CityFrame
import AffineTransfer

namespace Andreev.Direct

open Andreev.Two Andreev.Two.Affine

def readLength (d : ℕ) := 372 * (d^2+1) * 2^d

theorem read_length (d : ℕ) :
    readLength d = cost 3 (Fintype.card (Place d)) (Fintype.card (Place d)) 8 := by
  simp only [cost, lengthBound, Place, Position, TimeIndex, Fintype.card_prod,
    Fintype.card_fin, Fintype.card_bool, readLength]
  ring

#print axioms read_length

end Andreev.Direct
