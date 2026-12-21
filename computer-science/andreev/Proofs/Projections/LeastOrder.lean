import VerifierSum
import OrderDensity

namespace Andreev.Cuts

variable (K : ℕ → Type) [∀ i, Field (K i)] [∀ i, Fintype (K i)] (q k : ℕ → ℕ)

/-- Minimize the field order, so repeated occurrences of one order cost the same. -/
def Feasible (s m : ℕ) : Prop :=
  ∃ i, m = q i ∧ RealizesAll (K i) (k (q i)) s

def LeastCosts (Q : ℕ → ℕ) : Prop :=
  ∀ s, Feasible K q k s (Q s) ∧ ∀ m, Feasible K q k s m → Q s ≤ m

theorem least_costs_iff :
    (∃ Q, LeastCosts K q k Q) ↔ ∀ s, ∃ i, RealizesAll (K i) (k (q i)) s := by
  classical
  constructor
  · rintro ⟨Q,h⟩ s
    obtain ⟨i,_,ok⟩ := (h s).1
    exact ⟨i,ok⟩
  · intro all
    have h (s : ℕ) : ∃ m, Feasible K q k s m := by
      obtain ⟨i,ok⟩ := all s
      exact ⟨_,i,rfl,ok⟩
    exact ⟨fun s => Nat.find (h s), fun s => ⟨Nat.find_spec (h s),
      fun _ ok => Nat.find_min' (h s) ok⟩⟩

theorem least_costs_unique {Q R : ℕ → ℕ} (a : LeastCosts K q k Q)
    (b : LeastCosts K q k R) : Q = R := by
  funext s
  exact le_antisymm ((a s).2 _ (b s).1) ((b s).2 _ (a s).1)

#print axioms least_costs_iff
#print axioms least_costs_unique

end Andreev.Cuts
