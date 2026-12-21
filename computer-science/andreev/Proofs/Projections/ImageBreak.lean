import CutSwap
import ImageSupport
import FactorVolume

namespace Andreev.Cuts

open Andreev.Projection

variable {K X : Type} [Field K] [Fintype K] [DecidableEq K] {k : ℕ}

/-- A prefix can end at any positive number of variable factors. -/
theorem image_break [Fintype X] (e : K ≃ Fin (Fintype.card K))
    (u : K × K → Factor ℝ X) (p : BoundedPolynomial K k) (j : ℕ) (hj : 0 < j)
    (enough : j ≤ volume (amount Finset.univ (chosen u p))) :
    ∃ t : K, volume (amount (through e t) (chosen u p)) = j := by
  rw [volume_amount] at enough
  obtain ⟨t, _, cut⟩ := through_split e _ j hj enough
  refine ⟨t, ?_⟩
  rw [volume_amount, ← cut]
  congr 1
  ext x
  simp [and_comm]

/-- Equal records permit exchanging live pieces under nonnegative substitution. -/
theorem live_exchange (e : K ≃ Fin (Fintype.card K)) (u : K × K → Factor ℝ X)
    (hu : Nonnegative u) (p q : BoundedPolynomial K k) (hp : Live u p) (hq : Live u q)
    {t v : K} (same : recordAt e p t = recordAt e q v) :
    amount (through e t) (chosen u p) + amount (through e v)ᶜ (chosen u q) ∈
      (imageNW k u).support := by
  obtain ⟨rfl, h, hh⟩ := exchange e p q same
  have onPrefix : ∀ x ∈ through e t, chosen u h x = chosen u p x := by
    intro x hx
    have le : e x ≤ e t := by simpa [through] using hx
    simp [chosen, hh x, le]
  have onSuffix : ∀ x ∈ (through e t)ᶜ, chosen u h x = chosen u q x := by
    intro x hx
    have nle : ¬e x ≤ e t := by simpa [through] using hx
    simp [chosen, hh x, nle]
  apply (live_iff k u hu _).mpr
  refine ⟨h, ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ through e t
    · simpa only [onPrefix x hx] using (show 0 < scalar (chosen u p x) from hp x)
    · have hxc : x ∈ (through e t)ᶜ := Finset.mem_compl.mpr hx
      simpa only [onSuffix x hxc] using (show 0 < scalar (chosen u q x) from hq x)
  · unfold amount
    rw [← Finset.sum_add_sum_compl (through e t) (fun x => power (chosen u h x))]
    congr 1
    · exact Finset.sum_congr rfl fun x hx => congrArg power (onPrefix x hx)
    · exact Finset.sum_congr rfl fun x hx => congrArg power (onSuffix x hx)

#print axioms Andreev.Cuts.image_break
#print axioms Andreev.Cuts.live_exchange

end Andreev.Cuts
