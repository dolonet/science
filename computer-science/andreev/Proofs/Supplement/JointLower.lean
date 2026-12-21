import JointOrder
import JointSupport
import CostLimit

namespace Andreev.Cost

open DG285.Plane Andreev.Projection DG29.NW

/-- The order on the left belongs to the source of the projection.
It need not be the order of the field used to construct the catalogue. -/
theorem projection_capacity (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {s b k B e : ℕ} {K E R : Type} [Field K] [Field E] [Fintype E] [Field R]
      (t : Catalogue K k s b B), N ≤ s →
      IsProjection (nisanWigderson E R e) (t.jointPolynomial R) →
      (1-ε) * s * Real.logb 2 s ≤ (e+1 : ℝ) * Real.logb 2 (Fintype.card E) := by
  obtain ⟨N,_,hN⟩ := choice_budget ε he
  refine ⟨N,?_⟩
  intro s b k B e K E R _ _ _ _ t hs h
  obtain ⟨L,d,w,hw,room,lower,_⟩ := hN s s hs le_rfl
  have count := t.projection_count room h
  have hq : (0 : ℝ) < Fintype.card E := by exact_mod_cast Fintype.card_pos
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  have hpow : (w:ℝ)^(L*d) ≤ (Fintype.card E : ℝ)^(e+1) := by exact_mod_cast count
  have log := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (pow_pos hw' _) hpow
  rw [Real.logb_pow hw', Real.logb_pow hq, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at log
  exact lower.trans log

theorem projection_lower :
    ∃ N : ℕ, ∀ {s b k B : ℕ} {K E R : Type} [Field K] [Field E] [Fintype E] [Field R]
      (t : Catalogue K k s b B), N ≤ s →
      IsProjection (nisanWigderson E R (johnson (Fintype.card E))) (t.jointPolynomial R) →
      (s:ℝ)^2 * Real.logb 2 s ≤ 12 * Fintype.card E := by
  obtain ⟨N,hN⟩ := projection_capacity (1/2) (by norm_num)
  refine ⟨max 512 N,?_⟩
  intro s b k B K E R _ _ _ _ t hs h
  obtain ⟨big,hn⟩ := max_le_iff.mp hs
  have hi := hN t hn h
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num] at hi
  exact joint_order big Fintype.one_lt_card hi

#print axioms projection_capacity
#print axioms projection_lower

end Andreev.Cost
