import ExactHalf
import Trails
import Mathlib.Tactic.Ring

namespace Andreev.ExactRoute

open Finset Andreev.Word
open scoped Classical

variable {K : Type} [Field K] [DecidableEq K] [Fintype K]

private theorem swap_bound {X : Type} [DecidableEq X] (S : Finset X) (p : X → X → Prop)
    [∀ x y, Decidable (p x y)] :
    ((S ×ˢ S).filter fun t => p t.2 t.1).card ≤
      ((S ×ˢ S).filter fun t => p t.1 t.2).card := by
  rw [← card_image_of_injective _ Prod.swap_injective]
  apply card_le_card
  rintro _ h
  obtain ⟨⟨x,y⟩,hmem,rfl⟩ := mem_image.mp h
  obtain ⟨hxy,hp⟩ := mem_filter.mp hmem
  exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hxy).symm, hp⟩

/-- For any common bound on the lengths of the selected words,
count visits by all ordered pairs at each address. -/
theorem visits {c : K} (hc : c ≠ 0) (w : K → List Bool) {L : ℕ}
    (hl : ∀ i, (w i).length ≤ L) (S : Finset (Option K))
    (m : Option K → Option K → Option K)
    (hm : Andreev.ExactRoute.Balanced (fun x => univ.image (fun i => walk c (w i) x)) S m)
    (i j : Option K → Option K → K)
    (hi : ∀ x ∈ S, ∀ y ∈ S, walk c (w (i x y)) x = m x y)
    (hj : ∀ y ∈ S, ∀ x ∈ S, walk c (w (j y x)) y = m x y) (z : Option K) :
    ((S ×ˢ S).filter fun p =>
      z ∈ trail c p.1 (w (i p.1 p.2)) ∪ trail c p.2 (w (j p.2 p.1))).card ≤
      24*Fintype.card K*(L+1) := by
  let f (i : K) := walk c (w i)
  let H (i : K) (x : Option K) := trail c x (w i)
  have load (a z) : (univ.filter fun x => z ∈ H a x).card ≤ L+1 :=
    (trail_load hc z (w a)).trans (Nat.add_le_add_right (hl a) 1)
  have h₁ := half_load S m f H i (L+1) load hm.2.1 hi z
  have h₂ := (swap_bound S (fun y x => z ∈ H (j y x) y)).trans
    (half_load S (fun y x => m x y) f H j (L+1) load hm.2.2 hj z)
  simp only [mem_union, filter_or]
  exact (card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans (le_of_eq (by ring)))

#print axioms visits

end Andreev.ExactRoute
