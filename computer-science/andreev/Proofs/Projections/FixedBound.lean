import Reflection

namespace Andreev.Two

variable {K : Type} [Field K]

private theorem slope (r : Reflection K) {x y : K} (hx : r.hits x x) (hy : r.hits y y)
    (ne : x ≠ y) : r.c*(x+y) = r.a+r.a := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr ne)
  unfold Reflection.hits at hx hy
  linear_combination hy - hx

theorem Reflection.fixed_bound [Fintype K] [DecidableEq K] (r : Reflection K) :
    (Finset.univ.filter (fun x => r.hits x x)).card ≤ 2 := by
  by_contra! h
  obtain ⟨x,y,z,hx,hy,hz,hxy,hxz,hyz⟩ := Finset.two_lt_card_iff.mp h
  simp only [Finset.mem_filter,Finset.mem_univ,true_and] at hx hy hz
  have one := slope r hx hy hxy
  have two := slope r hx hz hxz
  have zero : r.c = 0 := by
    by_contra hn
    exact hyz (add_left_cancel (mul_left_cancel₀ hn (one.trans two.symm)))
  rw [zero,zero_mul] at one
  have diagonal := eq_neg_of_add_eq_zero_left one.symm
  have top : r.b = 0 := by
    unfold hits at hx
    linear_combination hx + x^2 * zero - x * one.symm
  exact r.proper.elim (fun h => h top) (fun h => h.elim (fun e => e zero) (fun e => e diagonal))

#print axioms Reflection.fixed_bound

end Andreev.Two
