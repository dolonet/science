import ProgramCost

namespace Andreev.LiftCost

open DG285.ProgramCost Polynomial

/-- Unique readout at degree cap `3 * ℓ - 1` with `2 * ℓ` fixed symbols
requires at least `2 * m * ℓ` additive binary checks. -/
theorem checks_lower {K : Type} [Field K] [Fintype K] {ℓ m : ℕ}
    (T R : Finset K) (hq : Fintype.card K = 2 ^ (2 * m)) (hT : T.card = 2 * ℓ)
    (check : (i : ↥R) → K →+ ZMod 2) (f : K[X]) (hf : f.natDegree ≤ 3 * ℓ - 1)
    (hℓ : 0 < ℓ) (unique : ∀ g : K[X], g.natDegree ≤ 3 * ℓ - 1 →
      (∀ z ∈ T, g.eval z = f.eval z) →
      (∀ i : ↥R, check i (g.eval i.val) = check i (f.eval i.val)) → g = f) :
    2 * m * ℓ ≤ R.card := by
  classical
  let code (g : Vanishing (3 * ℓ - 1) T) : R → ZMod 2 :=
    fun i => check i (g.val.val.eval i.val)
  have hcode : Function.Injective code := by
    intro g h heq
    have hd : (g.val.val - h.val.val).natDegree ≤ 3 * ℓ - 1 := by
      simpa only [max_self] using natDegree_sub_le_of_le g.val.property h.val.property
    have hg : (f + (g.val.val - h.val.val)).natDegree ≤ 3 * ℓ - 1 := by
      simpa only [max_self] using natDegree_add_le_of_le hf hd
    have hfixed : ∀ z ∈ T, (f + (g.val.val - h.val.val)).eval z = f.eval z := by
      intro z hz
      rw [eval_add, eval_sub, g.property z hz, h.property z hz, sub_self, add_zero]
    have hchecks : ∀ i : ↥R, check i ((f + (g.val.val - h.val.val)).eval i.val) =
        check i (f.eval i.val) := by
      intro i
      have hi := congrFun heq i
      change check i (g.val.val.eval i.val) = check i (h.val.val.eval i.val) at hi
      rw [eval_add, eval_sub, map_add, map_sub, hi, sub_self, add_zero]
    have hdiff : g.val.val - h.val.val = 0 :=
      add_left_cancel ((unique _ hg hfixed hchecks).trans (add_zero f).symm)
    exact Subtype.ext (Subtype.ext (eq_of_sub_eq_zero hdiff))
  have hcard := Fintype.card_le_of_injective code hcode
  have hexp : 3 * ℓ - 1 + 1 - T.card = ℓ := by omega
  rw [card_vanishing, hexp, hq, ← pow_mul] at hcard
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (by simpa [ZMod.card] using hcard)

end Andreev.LiftCost

#print axioms Andreev.LiftCost.checks_lower
