import TwoReadings

namespace Andreev.Two

namespace Affine

variable {F : Type} [Field F]

def reciprocal (a : F) (ha : a ≠ 0) : Reflection F where
  a := 0
  b := a
  c := 1
  det := by simpa using ha
  proper := Or.inl ha

theorem reciprocal_act (a : F) (ha : a ≠ 0) (x : F) (hx : x ≠ 0) :
    (reciprocal a ha).act (some x) = some (a / x) := by
  rw [Reflection.act_some_iff]
  simp [Reflection.hits,reciprocal,mul_div_cancel₀ _ hx]

/-- At the identity parameter the corresponding weight will be zero. -/
noncomputable def slide (e : F) : Reflection F := by
  classical
  by_cases h : e ≠ 0 ∨ (-1 : F) ≠ 1
  · exact ⟨-1,e,0,by simp,h.imp_right fun h' => Or.inr (by simpa using h')⟩
  · exact reciprocal 1 one_ne_zero

theorem slide_act (e x : F) (h : e - x ≠ x) :
    (slide e).act (some x) = some (e - x) := by
  have good : e ≠ 0 ∨ (-1 : F) ≠ 1 := by
    by_contra hn
    push_neg at hn
    apply h
    rw [hn.1,zero_sub,← neg_one_mul,hn.2,one_mul]
  rw [Reflection.act_some_iff]
  simp [slide,good,Reflection.hits,sub_eq_add_neg,add_comm]

def multiplier (ξ : F) (b : Bool) : F := if b then ξ^2 else 1

def factor (ξ : F) (p : Bool × Bool) : F :=
  (if p.1 then ξ else 1) * multiplier ξ p.2

theorem factor_ne (ξ : F) (hξ : ξ ≠ 0) (p : Bool × Bool) : factor ξ p ≠ 0 := by
  simp only [factor,multiplier]
  split_ifs <;> simp [hξ]

abbrev Family (J E : Type) := J ⊕ (Bool × Bool) ⊕ E

noncomputable def maps {J E : Type} (r : J → Reflection F) (ξ : F) (hξ : ξ ≠ 0)
    (offset : E → F) : Family J E → Reflection F
  | .inl j => r j
  | .inr (.inl p) => reciprocal (factor ξ p) (factor_ne ξ hξ p)
  | .inr (.inr k) => slide (offset k)

theorem maps_card (J E : Type) [Fintype J] [Fintype E] :
    Fintype.card (Family J E) = Fintype.card J + 4 + Fintype.card E := by
  simp [Family,add_assoc]

end Affine

#print axioms Affine.reciprocal_act
#print axioms Affine.slide_act
#print axioms Affine.factor_ne
#print axioms Affine.maps_card

end Andreev.Two
