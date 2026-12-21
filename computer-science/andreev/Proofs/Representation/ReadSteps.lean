import ReadProgram
import MembershipHorner

namespace Andreev.Bit

open Andreev.Projection

/-- Each coefficient is represented by a fixed-length unary block.
These bits are independent of the evaluation address. -/
def digits (q a : ℕ) : List Bool :=
  List.replicate (q * a) true ++ List.replicate (q*q - q*a) false

variable {K : Type} [Field K] {q k : ℕ}

def transitions (e : Fin q ≃ K) (x : K) : List ℕ :=
  List.ofFn fun i : Fin (q*q) =>
    let pair := finProdFinEquiv.symm i
    (e.symm (e pair.1 + x * e pair.2)).val

def stepOps (e : Fin q ≃ K) (x a : K) : List Op :=
  (digits q (e.symm a).val).map Op.add ++ [.table (transitions e x)]

def rowOps (e : Fin q ≃ K) (x : K) (y : K → Bool) (f : BoundedPolynomial K k) : List Op :=
  List.replicate (e.symm 0).val (.add true) ++
  (List.finRange (k + 1)).reverse.bind (fun i => stepOps e x (f.val.coeff i.val)) ++
  [.table (List.ofFn (fun i => (y (e i)).toNat)), .emit]

end Andreev.Bit
