import WordCuts
import HCChain

namespace Andreev.Cuts

open DG285.HCProjection
open scoped Classical

variable {V : Type} [Fintype V]

abbrev Tours (root : V) := {σ : Equiv.Perm V // CyclicOrder σ root}

def nextCity (root : V) (x : Tours root) (i : V) : V := x.val i

theorem next_injective (root : V) : Function.Injective (nextCity root) := by
  intro a b h
  exact Subtype.ext (Equiv.ext (congrFun h))

#print axioms next_injective

end Andreev.Cuts
