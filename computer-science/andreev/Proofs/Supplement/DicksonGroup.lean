import DicksonData
import PowerDescent

namespace Andreev.Dickson

variable {E K : Type} [Field E] [Field K]

def Act (q : ℕ) (tw : Bool) (u : Eˣ) : Prop :=
  u^q = if tw then u⁻¹ else u

def order (q : ℕ) (tw : Bool) := if tw then q+1 else q-1

def Mode (q m : ℕ) (tw : Bool) : Prop :=
  (tw = false ∧ q % 3 = 1 ∧ m = q) ∨ (tw = true ∧ q % 3 = 2 ∧ m = q^2)

def Kernel (χ : Eˣ →* Multiplicative (ZMod 3)) : Prop :=
  ∀ u : Eˣ, χ u = 1 ↔ ∃ v : Eˣ, u = v^3

variable {q : ℕ} {tw : Bool} {u v : Eˣ}

theorem Act.mul (hu : Act q tw u) (hv : Act q tw v) : Act q tw (u*v) := by
  cases tw <;> simp_all [Act,mul_pow,mul_comm]

theorem Act.inv (hu : Act q tw u) : Act q tw (u⁻¹) := by
  cases tw <;> simp_all [Act,inv_pow]

theorem Act.pow (hu : Act q tw u) (n : ℕ) : Act q tw (u^n) := by
  unfold Act
  rw [← pow_mul, Nat.mul_comm, pow_mul, hu]
  split <;> simp_all [inv_pow]

theorem act_iff (hq : 1 ≤ q) : Act q tw u ↔ u^order q tw = 1 := by
  cases tw
  · simp only [Act,order,Bool.false_eq_true,if_false]
    conv_lhs => lhs; rw [← Nat.sub_add_cancel hq, pow_succ]
    exact ⟨fun h => mul_right_cancel (h.trans (one_mul u).symm),fun h => by rw [h,one_mul]⟩
  · simp [Act,order,pow_succ,mul_eq_one_iff_eq_inv]

theorem Act.descend [Fintype K] (e : K →+* E) (hu : Act (Fintype.card K) tw u) :
    ∃ z, e z = J u := by
  obtain ⟨σ,hs,_,pre⟩ := Andreev.PowerDescent.exists_cardFrobenius e
  apply pre
  have act (v : Eˣ) (hv : Act (Fintype.card K) tw v) :
      σ (v : E) = ↑(if tw then v⁻¹ else v) := by
    rw [hs, ← Units.val_pow_eq_pow_val, hv]
  rw [J,map_add,act _ hu,act _ hu.inv]
  cases tw <;> simp [add_comm]

#print axioms Act.mul
#print axioms Act.inv
#print axioms Act.pow
#print axioms act_iff
#print axioms Act.descend

end Andreev.Dickson
