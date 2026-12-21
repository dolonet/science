import FieldSelection

namespace Andreev.Bit

def digitBit (n j : ℕ) : Bool := decide (n / 2^j % 2 = 1)

def widthBits (n l : ℕ) : List Bool :=
  List.ofFn (fun j : Fin l => digitBit n j.val)

theorem widthBits_length (n l : ℕ) : (widthBits n l).length = l := List.length_ofFn _

def bitCarry (n b : ℕ) : ℕ → ℕ
  | 0 => 0
  | j+1 => (bitCarry n b j + (if digitBit n j then b else 0)) / 2

#print axioms digitBit
#print axioms widthBits_length
#print axioms bitCarry

end Andreev.Bit
