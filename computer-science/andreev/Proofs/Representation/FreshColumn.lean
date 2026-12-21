import GreedyBasis
import SelectColumns
import TableFold

namespace Andreev.Bit

variable {V C B : Type} [AddCommGroup V]

/-- A new column needs an unused key and an independent value. -/
def freshColumn (F : Type) [Field F] [Module F V] (den : C → B) (col : C → V)
    (s : C → Prop) (a : C) : Prop :=
  (¬ ∃ j, s j ∧ den j = den a) ∧ col a ∉ Submodule.span F (Set.range (fun j : {c // s c} => col j.val))

#print axioms freshColumn

end Andreev.Bit
