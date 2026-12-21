import CircuitReduction
import JohnsonTime

namespace Andreev.Bit

open Andreev.Projection Polynomial

def flagged (p : Polynomial ℕ) (R : BitRelation) : BitRelation := fun x w =>
  w = List.replicate (p.eval x.length + 1) false ∨ ∃ v, w = true :: v ∧ R x v

def zeroAssignment (n : ℕ) : Fin n → Bool := fun _ => false

def offsetMatrix {K : Type} [Field K] {q k : ℕ} (e : Fin q ≃ K) (M : Fin (q*q) → Bool)
    (f : BoundedPolynomial K k) (v : Fin (q*q)) : Bool :=
  let u := finProdFinEquiv.symm v
  M (finProdFinEquiv (u.1,e.symm (e u.2 + f.val.eval (e u.1))))

#print axioms flagged
#print axioms offsetMatrix

end Andreev.Bit
