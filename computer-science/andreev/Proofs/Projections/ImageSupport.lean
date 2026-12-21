import ExpandImage

namespace Andreev.Cuts

open Andreev.Projection

attribute [local instance] boundedPolynomialFintype

variable {K F X : Type} [Field K] [Fintype K] [Field F] {k : ℕ}

noncomputable def chosen (u : K × K → Factor F X) (p : BoundedPolynomial K k) (x : K) :=
  u (x, p.val.eval x)

def Nonnegative (u : K × K → Factor ℝ X) := ∀ c, 0 ≤ scalar (u c)

def Live (u : K × K → Factor ℝ X) (p : BoundedPolynomial K k) :=
  ∀ x, 0 < scalar (chosen u p x)

def PositiveImage (K : Type) [Field K] [Fintype K] (k : ℕ) (g : MvPolynomial X ℝ) :=
  ∃ u : K × K → Factor ℝ X, Nonnegative u ∧ imageNW k u = g

/-- This inequality holds over arbitrary coefficient fields, including with cancellation. -/
theorem image_card (k : ℕ) (u : K × K → Factor F X) :
    (imageNW k u).support.card ≤ Fintype.card K ^ (k+1) := by
  classical
  let m := fun p : BoundedPolynomial K k => amount Finset.univ (chosen u p)
  have sub : (imageNW k u).support ⊆ Finset.univ.image m := by
    intro a ha
    obtain ⟨p,hp⟩ := support_image _ _ _ ha
    exact Finset.mem_image.mpr ⟨p,Finset.mem_univ _,hp⟩
  apply (Finset.card_le_card sub).trans
  apply Finset.card_image_le.trans
  rw [Finset.card_univ, Fintype.card_congr (boundedPolynomialEquiv k),
    Fintype.card_fun, Fintype.card_fin]

/-- Every surviving product contributes to the support under nonnegative substitution. -/
theorem live_iff (k : ℕ) (u : K × K → Factor ℝ X) (hu : Nonnegative u)
    (a : X →₀ ℕ) :
    a ∈ (imageNW k u).support ↔
      ∃ p : BoundedPolynomial K k, Live u p ∧ amount Finset.univ (chosen u p) = a := by
  classical
  rw [imageNW_eq, positive_support _ _ (fun p => Finset.prod_nonneg (fun _ _ => hu _))]
  constructor
  · rintro ⟨p,hp,ha⟩
    refine ⟨p,fun x => ?_,ha⟩
    exact lt_of_le_of_ne (hu _) (Finset.prod_ne_zero_iff.mp hp.ne' x (Finset.mem_univ _)).symm
  · rintro ⟨p,hp,ha⟩
    exact ⟨p, Finset.prod_pos (fun x _ => hp x),ha⟩

#print axioms image_card
#print axioms live_iff
#print axioms PositiveImage

end Andreev.Cuts
