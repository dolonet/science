import DicksonData

namespace Andreev.Dickson

theorem pair {E : Type} [Field E] {w : Eˣ} (hw : w^3 = 1) (hne : w ≠ 1)
    {x y : E} (ne : x ≠ y) (eq : D x = D y) : ∃ v : Eˣ, J v = x ∧ J (w*v) = y := by
  let a : E := w
  let b : E := ↑(w⁻¹)
  have hcub : a^3 = 1 := by
    simpa only [a, Units.val_pow_eq_pow_val, Units.val_one] using
      congrArg (fun u : Eˣ => (u : E)) hw
  have ha : a ≠ 1 := fun h => hne (Units.ext h)
  have hab : a*b = 1 := w.val_inv
  have hb : a^2 = b := calc
    a^2 = a^3*b := by linear_combination -a^2 * hab
    _ = b := by rw [hcub, one_mul]
  have hsum : a+b = -1 := by
    have h : (a-1)*(a^2+a+1) = 0 := by linear_combination hcub
    linear_combination (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ha) - hb
  have hdiff : a-b ≠ 0 := by
    intro h
    have h' : (a-1)*a = 0 := by linear_combination hb - h
    exact ha (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right w.ne_zero))
  have hsq : (a-b)^2 = -3 := by
    linear_combination (a+b-1)*hsum - 4*hab
  have hfiber : x^2+x*y+y^2 = 3 := by
    have h : (x-y)*(x^2+x*y+y^2-3) = 0 := by
      unfold D at eq
      linear_combination eq
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr ne))
  have hprod : (y-b*x)*(a*x-y) = (a-b)^2 := by
    linear_combination (x*y)*hsum - x^2*hab - hfiber - hsq
  have hv : (y-b*x)/(a-b) * ((a*x-y)/(a-b)) = 1 := by
    rw [div_mul_div_comm, ← pow_two, hprod]
    exact div_self (pow_ne_zero _ hdiff)
  let v : Eˣ := ⟨_, _, hv, by rw [mul_comm]; exact hv⟩
  refine ⟨v, ?_, ?_⟩
  · change (y-b*x)/(a-b) + (a*x-y)/(a-b) = x
    field_simp [hdiff]
    ring
  · change a*((y-b*x)/(a-b)) + ((a*x-y)/(a-b))*b = y
    field_simp [hdiff]
    ring

#print axioms Andreev.Dickson.pair

end Andreev.Dickson
