import CubeLower
import CubeRepresent

namespace Andreev.Modular

variable {I K : Type} [DecidableEq I] [Fintype I] [Field K]
  {m d : ℕ} {P : Finset I → K}

noncomputable def maj (m : ℕ) (x : Finset I) : K := if m < x.card then 1 else 0

/-- A low-degree function vanishing on the upper half vanishes everywhere. -/
theorem high_zero (hi : Fintype.card I = 2*m+1) (h : Deg I K m P)
    (hz : ∀ x : Finset I, m < x.card → P x = 0) : ∀ x, P x = 0 := by
  have he : ∀ x, P xᶜ = 0 := h.flip.represents.zero (fun x hx =>
    hz _ (by rw [Finset.card_compl,hi]; omega))
  intro x
  simpa only [compl_compl] using he xᶜ

theorem separate_majority (hi : Fintype.card I = 2*m+1) (hd : d ≤ m) (hp : Deg I K d P)
    {g : Finset I → K} (hg : Deg I K (m-d) g)
    (he : ∀ x, (maj m x - P x) * g x = 0) : ∀ x, g x = 0 := by
  have hpg : ∀ x, P x * g x = 0 := by
    refine ((hp.mul hg).le (show d + (m-d) ≤ m by omega)).represents.zero ?_
    intro x hx
    simpa [maj, not_lt.mpr hx, neg_mul] using he x
  apply high_zero hi (hg.le (Nat.sub_le _ _))
  intro x hx
  simpa [sub_mul, hpg x, maj, hx] using he x

theorem majority_errors [Fintype K] [DecidableEq K] (hi : Fintype.card I = 2*m+1)
    (hd : d ≤ m) (hp : Deg I K d P) :
    Fintype.card (Bottom I (m-d)) ≤ Fintype.card {x : Finset I // P x ≠ maj m x} := by
  let E := {x : Finset I // P x ≠ maj m x}
  let F (a : Bottom I (m-d) → K) (x : E) := (maj m x.val - P x.val) * lowerSum a x.val
  have inj : Function.Injective F := by
    intro a b hab
    apply lower_injective
    have hz : ∀ x, lowerSum a x - lowerSum b x = 0 := by
      refine separate_majority hi hd hp ((lower_degree a).sub (lower_degree b)) ?_
      intro x
      by_cases he : P x = maj m x
      · simp [he]
      · rw [mul_sub]
        exact sub_eq_zero.mpr (congrFun hab (⟨x,he⟩ : E))
    exact funext fun x => sub_eq_zero.mp (hz x)
  have hc := Fintype.card_le_of_injective _ inj
  rw [Fintype.card_fun, Fintype.card_fun] at hc
  by_contra! h
  exact not_lt_of_ge hc (Nat.pow_lt_pow_right Fintype.one_lt_card h)

#print axioms high_zero
#print axioms separate_majority
#print axioms majority_errors

end Andreev.Modular
