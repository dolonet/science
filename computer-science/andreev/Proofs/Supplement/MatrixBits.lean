import MatrixScan
import MembershipField

namespace Andreev.Bit

open Turing DG285.Membership.FieldInput Polynomial

/-- The order on pairs is the fixed product enumeration. -/
def cells {q : ℕ} (a : Fin q → Fin q → Bool) : List Bool :=
  List.ofFn fun i : Fin (q * q) => Function.uncurry a (finProdFinEquiv.symm i)

theorem cells_length {q : ℕ} (a : Fin q → Fin q → Bool) : (cells a).length = q^2 := by
  rw [cells, List.length_ofFn, pow_two]

theorem cells_injective (q : ℕ) : Function.Injective (cells (q := q)) := by
  intro a b h
  have he := List.ofFn_injective h
  funext x y
  have := congrFun he (finProdFinEquiv (x,y))
  simpa only [Equiv.symm_apply_apply, Function.uncurry_apply_pair] using this

/-- Every digit-indexed matrix, including the matrices of Certified,
passes the length test once the counter is prepared. -/
def cells_pass {p : ℕ} [hp : Fact p.Prime] (f : (ZMod p)[X])
    (a : Fin (Q f) → Fin (Q f) → Bool) :
    TM2OutputsInTime lengthScan (scanInput p f.natDegree (cells a))
      (some [true]) (2 * Q f ^ 2 + 4) := by
  have he := matrix_scan hp.out.two_le f.natDegree (cells a)
  rw [cells_length, show (p ^ f.natDegree)^2 = Q f ^ 2 from rfl, decide_eq_true rfl] at he
  exact he

#print axioms cells_length
#print axioms cells_injective
#print axioms cells_pass

end Andreev.Bit
