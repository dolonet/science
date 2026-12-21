import DicksonGroup

namespace Andreev.Dickson

variable {E K : Type} [Field E] [Field K]

def Special (z : K) : Prop := z = 2 ∨ z = -2

theorem J_one : J (1 : Eˣ) = 2 := by simp [J,one_add_one_eq_two]

theorem J_neg_one : J (-1 : Eˣ) = -2 := by
  simp [J,← neg_add,one_add_one_eq_two]

theorem self_iff {u : Eˣ} : u = u⁻¹ ↔ u = 1 ∨ u = -1 := by
  constructor
  · intro h
    have hu : (u : E)^2 = 1 := by
      rw [sq]
      exact congrArg (fun v : Eˣ => (v : E)) (mul_eq_one_iff_eq_inv.mpr h)
    exact (sq_eq_one_iff.mp hu).imp (fun h => Units.ext h) (fun h => Units.ext h)
  · rintro (rfl|rfl) <;> simp

theorem special_iff (e : K →+* E) {u : Eˣ} {z : K} (hz : J u = e z) :
    Special z ↔ u = u⁻¹ := by
  rw [self_iff]
  have hp : z = 2 ↔ u = 1 := by
    rw [← e.injective.eq_iff, ← hz, map_ofNat, ← J_one, J_eq]
    simp
  have hn : z = -2 ↔ u = -1 := by
    rw [← e.injective.eq_iff, ← hz, map_neg, map_ofNat, ← J_neg_one, J_eq]
    simp
  exact or_congr hp hn

theorem special_unit [Fintype K] (e : K →+* E) (tw : Bool)
    {χ : Eˣ →* Multiplicative (ZMod 3)} (ker : Kernel χ) {z : K} (h : Special z) :
    ∃ u : Eˣ, Act (Fintype.card K) tw u ∧ χ u = 1 ∧ J u = e z := by
  have act (u : Eˣ) (hu : (u : E) = e (-1)) : u ^ Fintype.card K = u := by
    apply Units.ext
    rw [Units.val_pow_eq_pow_val,hu,← map_pow,FiniteField.pow_card]
  rcases h with rfl|rfl
  · exact ⟨1,by simp [Act],map_one χ,by rw [J_one,map_ofNat]⟩
  · refine ⟨-1,?_,(ker _).mpr ⟨-1,by rw [show (3:ℕ) = 2+1 by rfl,pow_succ,neg_sq,one_pow,one_mul]⟩,by rw [J_neg_one,map_neg,map_ofNat]⟩
    simp [Act,act (-1) (by simp)]

#print axioms J_one
#print axioms J_neg_one
#print axioms self_iff
#print axioms special_iff
#print axioms special_unit

end Andreev.Dickson
