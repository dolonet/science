import SixNumber
import SixSpan

namespace Andreev.SixCheck

variable {K : Type*} [Field K]

def basisBit (a b : K) (j : ℕ) : K :=
  if j < 10 then a^j else b * a^(j-10)

def absTr (z : K) := tr10 (z^1024 + z)

def highPart (z : K) := z^1024 + z

def lowPart (b z : K) := highPart ((b+1)*z)

def liftBit [CharP K 2] : ZMod 2 →+* K := ZMod.castHom (dvd_refl 2) K

end Andreev.SixCheck
