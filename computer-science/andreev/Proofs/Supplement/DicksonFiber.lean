import DicksonSpecial

namespace Andreev.Dickson

variable {K : Type} [Field K] [Fintype K]

noncomputable def fiber (z : K) : Finset K := by
  classical
  exact Finset.univ.filter (fun t => D t = z)

theorem mem_fiber {t z : K} : t ∈ fiber z ↔ D t = z := by
  classical
  simp [fiber]

theorem total : ∑ z : K, (fiber z).card = Fintype.card K := by
  classical
  simpa [fiber] using
    Finset.sum_card_fiberwise_eq_card_filter Finset.univ Finset.univ (D : K → K)

private theorem pair_sum {x y : K} (h : x ≠ y) (e : D x = D y) :
    x^2+x*y+y^2 = 3 := by
  have he : (x-y)*(x^2+x*y+y^2-3) = 0 := by
    unfold D at e
    linear_combination e
  exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (sub_ne_zero.mpr h))

theorem at_most_three (z : K) : (fiber z).card ≤ 3 := by
  classical
  by_cases h : 1 < (fiber z).card
  · obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp h
    apply le_trans _ (Finset.card_le_three (a := x) (b := y) (c := -(x+y)))
    refine Finset.card_le_card ?_
    intro t ht
    simp only [Finset.mem_insert,Finset.mem_singleton]
    by_cases tx : t = x
    · exact .inl tx
    by_cases ty : t = y
    · exact .inr (.inl ty)
    have htx := pair_sum tx ((mem_fiber.mp ht).trans (mem_fiber.mp hx).symm)
    have hty := pair_sum ty ((mem_fiber.mp ht).trans (mem_fiber.mp hy).symm)
    have hh : (x-y)*(t+(x+y)) = 0 := by linear_combination htx - hty
    exact .inr (.inr (eq_neg_of_add_eq_zero_left
      ((mul_eq_zero.mp hh).resolve_left (sub_ne_zero.mpr ne))))
  · omega

theorem special_bound {z : K} (h : Special z) : (fiber z).card ≤ 2 := by
  classical
  have upper (a b : K) (he : ∀ t, D t - z = (t-a)*(t-b)^2) :
      (fiber z).card ≤ 2 := by
    have sub : fiber z ⊆ {a,b} := by
      intro t ht
      have hh := sub_eq_zero.mpr (mem_fiber.mp ht)
      rw [he,mul_eq_zero,sq_eq_zero_iff,sub_eq_zero,sub_eq_zero] at hh
      simpa only [Finset.mem_insert,Finset.mem_singleton] using hh
    exact le_trans (Finset.card_le_card sub)
      ((Finset.card_insert_le _ _).trans (by simp))
  rcases h with rfl|rfl
  · exact upper 2 (-1) (fun t => by unfold D; ring)
  · exact upper (-2) 1 (fun t => by unfold D; ring)

#print axioms mem_fiber
#print axioms total
#print axioms at_most_three
#print axioms special_bound

end Andreev.Dickson
