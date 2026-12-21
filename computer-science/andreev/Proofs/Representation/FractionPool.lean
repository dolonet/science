import ReadPair
import SideSpan
import LabelDim
import PoolTime

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber

variable {K F T Y : Type} [Field K] [Field F] [Algebra F K] [AddCommGroup Y] [Module F Y]

abbrev FractionIndex (a b : K) := Pool a b × K

noncomputable def fractionNum (z : Numbering K) (a b : K) :
    Numbering (FractionIndex a b) := (poolNum z a b).prod z

noncomputable def fractionDen (a b : K) (i : FractionIndex a b) : K[X] :=
  cubicPool a b i.1

def sideCoeff (a b : K) : Pool a b → K := Sum.elim (fun _ => a) (fun _ => b)

noncomputable def fractionNumPoly (a b : K) (i : FractionIndex a b) : K[X] :=
  C i.2 * G (sideCoeff a b i.1)

noncomputable def fractionColumn (a b : K) (x : T → K) (ℓ : K →ₗ[F] Y)
    (i : FractionIndex a b) (t : T) : Y :=
  ℓ ((fractionNumPoly a b i).eval (x t) / (fractionDen a b i).eval (x t))

#print axioms FractionIndex
#print axioms fractionNum
#print axioms fractionDen
#print axioms sideCoeff
#print axioms fractionNumPoly
#print axioms fractionColumn

end Andreev.Bit
