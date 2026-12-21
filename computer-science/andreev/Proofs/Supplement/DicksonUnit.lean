import DicksonData

namespace Andreev.Dickson

variable {E : Type*} [Field E]

theorem square_relation {x : E} {u : Eˣ} (h : D x = J u) :
    (u : E)^2 - (x^3 - 3*x) * u + 1 = 0 := by
  change (u : E)^2 - D x * u + 1 = 0
  rw [h,J]
  have hi : ↑(u⁻¹) * (u : E) = 1 := u.inv_val
  linear_combination -hi

/-- Away from x = ±1 the root of the quadratic can be recovered
without adjoining anything to the field. -/
theorem lift_root {x : E} {u : Eˣ} (h : D x = J u) (hx : x^2 ≠ 1) :
    ∃ v : Eˣ, v^3 = u ∧ J v = x := by
  let y := ((u : E) + x) / (x^2 - 1)
  have den := sub_ne_zero.mpr hx
  have hy : y*(x^2-1) = (u : E)+x := div_mul_cancel₀ _ den
  have eq : y^2 - x*y + 1 = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 den)
    calc
      _ = (y*(x^2-1))^2 - x*(y*(x^2-1))*(x^2-1) + (x^2-1)^2 := by ring
      _ = 0*(x^2-1)^2 := by
        rw [hy]
        linear_combination square_relation h
  have mul : y * (x-y) = 1 := by linear_combination -eq
  let v : Eˣ := ⟨y,x-y,mul,(mul_comm _ _).trans mul⟩
  refine ⟨v,Units.ext ?_,?_⟩
  · rw [Units.val_pow_eq_pow_val]
    change y^3 = (u : E)
    linear_combination (y+x) * eq + hy
  · change y + (x-y) = x
    ring

theorem cube_of_preimage {x : E} {u : Eˣ} (h : D x = J u) : ∃ v : Eˣ, u = v^3 := by
  by_cases hx : x^2 = 1
  · have eq : (u : E) = -x := by
      have pow : ((u : E) + x)^2 = 0 := by
        linear_combination square_relation h + (x*(u : E)+1) * hx
      exact eq_neg_of_add_eq_zero_left (sq_eq_zero_iff.mp pow)
    refine ⟨u,Units.ext ?_⟩
    rw [Units.val_pow_eq_pow_val, pow_succ, eq, neg_sq, hx,one_mul]
  · obtain ⟨v,hv,_⟩ := lift_root h hx
    exact ⟨v,hv.symm⟩

#print axioms square_relation
#print axioms lift_root
#print axioms cube_of_preimage

end Andreev.Dickson
