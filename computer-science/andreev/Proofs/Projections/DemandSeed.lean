import Demand

namespace Andreev.VNP

open MvPolynomial

variable {U R : Type} [Field R] {n : ℕ}

def initialDemand (i : Fin n) (b : Bool) (j : Fin n) : ℕ :=
  if j = i ∧ b = true then 1 else 0

theorem demand_single (x : Fin n → MvPolynomial U R) (i : Fin n) :
    demand x (initialDemand i true) = x i := by
  simp [demand, initialDemand, apply_ite (fun m => _ ^ m)]

theorem demand_seed (x : Fin n → MvPolynomial U R) (i : Fin n) (c : R) {d : ℕ}
    (hd : (C c + x i).totalDegree ≤ d) :
    (∑ b : Bool, C (if b then 1 else c) * low d (demand x (initialDemand i b))) = C c + x i := by
  have hzero : demand x (initialDemand i false) = 1 := by
    simp [demand, initialDemand]
  have hone : low d (1 : MvPolynomial U R) = 1 := by
    rw [← map_one (C : R →+* MvPolynomial U R), low_C]
  calc
    _ = C c + low d (x i) := by
      simp [Fintype.sum_bool, demand_single, hzero, hone, add_comm]
    _ = low d (C c + x i) := by rw [low_add, low_C]
    _ = C c + x i := low_same hd

#print axioms Andreev.VNP.demand_single
#print axioms Andreev.VNP.demand_seed

end Andreev.VNP
