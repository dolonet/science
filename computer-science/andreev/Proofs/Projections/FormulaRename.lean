import WitnessCost

namespace Andreev.VNP

open DG285.HCVerifier

variable {I J : Type}

def renameBits (u : I → J) : Formula I → Formula J
  | .ref i => .ref (u i)
  | .const b => .const b
  | .neg a => .neg (renameBits u a)
  | .and a b => .and (renameBits u a) (renameBits u b)
  | .or a b => .or (renameBits u a) (renameBits u b)

@[simp] theorem gates_rename (u : I → J) (f : Formula I) :
    (renameBits u f).gates = f.gates := by
  induction f <;> simp_all [renameBits, Formula.gates]

@[simp] theorem eval_rename (u : I → J) (f : Formula I) (x : J → Bool) :
    Formula.eval x (renameBits u f) = Formula.eval (x ∘ u) f := by
  induction f <;> simp_all [renameBits, Formula.eval]

#print axioms gates_rename
#print axioms eval_rename

end Andreev.VNP
