import RootAcceptance
import CompileTime

namespace Andreev.Bit

abbrev PlanWire (n : ℕ) (V : Type) := Fin n ⊕ Unit ⊕ V

variable {n : ℕ} {V A : Type}

def planValue (x : Fin n → Bool) (z : V → Bool) : PlanWire n V → Bool
  | .inl a => x a
  | .inr (.inl _) => false
  | .inr (.inr v) => z v

/-- The order key need not be injective. -/
structure GatePlan (A : Type) (n : ℕ) (V : Type) where
  key : V → ℕ
  ports : V → A → PlanWire n V
  table : V → (A → Bool) → Bool
  earlier : ∀ v a w, ports v a = .inr (.inr w) → key w < key v
  out : V

def GatePlan.Valid (p : GatePlan A n V) (x : Fin n → Bool) (z : V → Bool) : Prop :=
  ∀ v, z v = p.table v (fun a => planValue x z (p.ports v a))

def GatePlan.accepted (p : GatePlan A n V) (x : Fin n → Bool) : Prop :=
  ∃ z, p.Valid x z ∧ z p.out = true

def PlanWire.order (n : ℕ) (e : Numbering V) : Numbering (PlanWire n V) :=
  (Numbering.fin n).sum ((Numbering.ofEquiv finOneEquiv).sum e)

def BeforeKey (e : Numbering V) (k : V → ℕ) (v w : V) : Prop :=
  k v < k w ∨ (k v = k w ∧ (e.rank v).val < (e.rank w).val)

#print axioms GatePlan.Valid
#print axioms GatePlan.accepted
#print axioms PlanWire.order
#print axioms BeforeKey

end Andreev.Bit
