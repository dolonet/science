import PaperPathsWalk
import ExactHalf

namespace Andreev.Paper

open Finset Andreev.ExactRoute
open scoped Classical

variable {K : Type} [Field K] [Fintype K] [DecidableEq K]

/-- Count actual visits along the A,D walks using the same balanced
meetings. This includes the extra intermediate visits from changing the
generating alphabet. -/
theorem directRoute_load {c : K} (hc : c ≠ 0) (w : K → List Bool)
    (S : Finset (Option K)) (m : Option K → Option K → Option K)
    (balanced : Balanced (fun x => univ.image (fun i => directWalk c (w i) x)) S m)
    (f g : Option K → Option K → K)
    (hit : ∀ x ∈ S, ∀ y ∈ S, directWalk c (w (f x y)) x = m x y)
    (back : ∀ y ∈ S, ∀ x ∈ S, directWalk c (w (g y x)) y = m x y) (z : Option K) :
    ((S ×ˢ S).filter fun p =>
      z ∈ directRoute c p.1 p.2 (w (f p.1 p.2)) (w (g p.2 p.1))).card ≤
        24 * Fintype.card K * (maxWordLength w + 1) := by
  let H (i : K) (x : Option K) := (halfVisits c x (w i)).toFinset
  let d := maxWordLength w + 1
  let forward := (S ×ˢ S).filter fun p => z ∈ H (f p.1 p.2) p.1
  let reverse := (S ×ˢ S).filter fun p => z ∈ H (g p.1 p.2) p.1
  let flipped := (S ×ˢ S).filter fun p => z ∈ H (g p.2 p.1) p.2
  have load (i z) : (univ.filter fun x => z ∈ H i x).card ≤ d :=
    (halfVisits_load hc z (w i)).trans (Nat.add_le_add_right (length_le_max w i) 1)
  have fbound : forward.card ≤ Fintype.card K * (d * 12) :=
    half_load S m (fun i => directWalk c (w i)) H f d load balanced.2.1 hit z
  have gbound : reverse.card ≤ Fintype.card K * (d * 12) :=
    half_load S (fun y x => m x y) (fun i => directWalk c (w i)) H g d load balanced.2.2 back z
  have swap : flipped.card ≤ reverse.card := by
    rw [← card_image_of_injective flipped Prod.swap_injective]
    apply card_le_card
    rintro _ h
    obtain ⟨⟨x,y⟩, hm, rfl⟩ := mem_image.mp h
    obtain ⟨hp, hz⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨mem_product.mpr (mem_product.mp hp).symm, hz⟩
  have cover : ((S ×ˢ S).filter fun p =>
      z ∈ directRoute c p.1 p.2 (w (f p.1 p.2)) (w (g p.2 p.1))) ⊆ forward ∪ flipped := by
    rintro ⟨x,y⟩ h
    obtain ⟨hp,hz⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hp
    have meet := (hit x hx y hy).trans (back y hy x hx).symm
    rw [← List.mem_toFinset, (directRoute_spec c x y _ _ meet).2.2.2, mem_union] at hz
    exact mem_union.mpr (hz.imp (fun h => mem_filter.mpr ⟨hp,h⟩) (fun h => mem_filter.mpr ⟨hp,h⟩))
  calc
    _ ≤ (forward ∪ flipped).card := card_le_card cover
    _ ≤ forward.card + flipped.card := card_union_le _ _
    _ ≤ Fintype.card K * (d*12) + Fintype.card K * (d*12) :=
      Nat.add_le_add fbound (swap.trans gbound)
    _ = _ := by dsimp [d]; ring

end Andreev.Paper

#print axioms Andreev.Paper.directRoute_load
