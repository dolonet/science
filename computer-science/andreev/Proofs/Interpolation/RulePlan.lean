import RootRules

namespace Andreev.Bit

open Andreev.Unroll

variable {V A : Type} {n : ℕ}

def makePlan (k : V → ℕ) (r : ∀ v, BitRule A n V k (k v)) (out : V) :
    GatePlan A n V where
  key := k
  ports v := (r v).wire
  table v := (r v).table
  earlier v := (r v).earlier
  out := out

theorem makePlan_valid (k : V → ℕ) (r : ∀ v, BitRule A n V k (k v)) (out : V)
    (x : Fin n → Bool) (z : V → Bool) :
    (makePlan k r out).Valid x z ↔ ∀ v, z v = (r v).run x z :=
  Iff.rfl

theorem GatePlan.valid_exists [Fintype V] [Fintype A] (p : GatePlan A n V)
    (a0 : A) (x : Fin n → Bool) : ∃ z, p.Valid x z := by
  let e := Numbering.ofEquiv (Fintype.equivFin V).symm
  let f := e.sorted p.key
  have lt : ∀ u v, p.key u < p.key v → (f.rank u).val < (f.rank v).val :=
    fun _ _ h => e.sorted_lt p.key h
  obtain ⟨_,_,make⟩ := program_circuit_size A
  obtain ⟨c,hc⟩ := make (p.program f lt a0) (Nat.succ_pos _)
  obtain ⟨z,hz,_⟩ := hc x
  exact ⟨_,(p.program_value f lt a0 x z hz).1⟩

#print axioms makePlan_valid
#print axioms GatePlan.valid_exists

end Andreev.Bit
