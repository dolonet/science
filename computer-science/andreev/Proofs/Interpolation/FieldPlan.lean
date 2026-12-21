import NearSetup
import NearFixed
import WideBinary
import ScopeMembership
import FixedSingle
import HighSingle

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

/-- Select the field using only the number of nodes of the verifier. -/
structure FieldPlan (u : FieldScope) (k : ℕ → ℕ) where
  pick : ℕ → FieldChoice
  below : ∀ m, k (pick m).q < (pick m).q
  scope : ∀ m, match u with
    | .all => True
    | .primes => (pick m).d = 1
    | .powers p => (pick m).p = p
  room : ∀ m, (48504000000 : ℝ) * ((m+2 : ℕ) : ℝ) * Real.logb 2 (pick m).q ≤
    min (k (pick m).q : ℝ) (Real.sqrt (pick m).q)
  write : ∀ {m : List Bool → ℕ}, WordTime id (fun i => marks (m i)) →
    WordTime id (fun i => (pick (m i)).word k)

theorem FieldChoice.degree_eq (a : FieldChoice) : a.f.natDegree = a.d :=
  DG29.Presentation.degree a.p a.d

theorem FieldChoice.order_eq (a : FieldChoice) : Q a.f = a.q :=
  congrArg (fun d => a.p ^ d) a.degree_eq

variable {u : FieldScope} {k : ℕ → ℕ}

noncomputable def FieldPlan.input (h : FieldPlan u k) {n m : ℕ} (c : RawCircuit n m) :
    WideInput := by
  let a := h.pick m
  letI : Fact (Irreducible a.f) := ⟨a.irred⟩
  exact WideInput.ofCircuit a.f a.monic (m+2) (k a.q) c (by omega) (by omega)
    (by rw [a.order_eq]; exact h.below m) (by rw [a.order_eq]; exact h.room m)

def FieldPlan.Solves (h : FieldPlan u k) : Prop :=
  ∀ {n m : List Bool → ℕ} (c : ∀ i, RawCircuit (n i) (m i)),
    ∃ w : ∀ i, (h.input (c i)).Table,
      WideInput.Timed (fun i => (h.input (c i)).raw) (fun i => h.input (c i)) w

#print axioms FieldPlan
#print axioms FieldChoice.degree_eq
#print axioms FieldChoice.order_eq
#print axioms FieldPlan.input
#print axioms FieldPlan.Solves

end Andreev.Bit
