import FiniteChart
import TransferBasis
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Two

open Finset Polynomial
variable {F X J : Type} [Field F] [Fintype X] [DecidableEq X]
  {x : X ↪ Option F} {r : J → Reflection F}

namespace SiteChart

variable (c : SiteChart x r)

/-- Keep the two factors separate even when some roots coincide. -/
noncomputable def denominator (j : J) : Polynomial F :=
  Lagrange.nodal univ c.site * Lagrange.nodal univ (c.image j)

noncomputable def factor (j : J) (y : X) : Polynomial F :=
  (C (c.flip j).c * Polynomial.X - C (c.flip j).a) *
    C (((c.flip j).a - (c.flip j).c * c.site y)⁻¹)

noncomputable def numerator (j : J) (i y : X) : Polynomial F :=
  Lagrange.nodal (univ.erase i) c.site *
    Lagrange.nodal (univ.erase y) (c.image j) * c.factor j y

noncomputable def sameDenom : Polynomial F :=
  Lagrange.nodal univ c.site * Lagrange.nodal univ c.site

noncomputable def sameNum (i y : X) : Polynomial F :=
  Lagrange.nodal (univ.erase i) c.site * Lagrange.nodal (univ.erase y) c.site

end SiteChart

#print axioms SiteChart.denominator
#print axioms SiteChart.factor
#print axioms SiteChart.numerator
#print axioms SiteChart.sameDenom
#print axioms SiteChart.sameNum

end Andreev.Two
