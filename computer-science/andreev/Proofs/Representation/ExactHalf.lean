import ExactSpec

namespace Andreev.ExactRoute

open Finset
open scoped Classical

variable {X A : Type} [DecidableEq X] [Fintype X] [Fintype A]

/-- Count a route half by the word, the start and one of the opposite endpoints
assigned to the corresponding meeting point. -/
theorem half_load (S : Finset X) (m : X → X → X) (f : A → X → X)
    (H : A → X → Finset X) (idx : X → X → A) (L : ℕ)
    (hload : ∀ i z, (univ.filter fun x => z ∈ H i x).card ≤ L)
    (hm : ∀ x ∈ S, ∀ t, (S.filter fun y => m x y = t).card ≤ 12)
    (hi : ∀ x ∈ S, ∀ y ∈ S, f (idx x y) x = m x y) (z : X) :
    ((S ×ˢ S).filter fun p => z ∈ H (idx p.1 p.2) p.1).card ≤ Fintype.card A * (L * 12) := by
  let starts (a : A) := univ.filter fun x => z ∈ H a x
  let rows (a : A) (x : X) := if x ∈ S then
    ({x} : Finset X) ×ˢ S.filter (fun y => m x y = f a x) else ∅
  have bound (a : A) (x : X) : (rows a x).card ≤ 12 := by
    by_cases h : x ∈ S
    · simpa [rows, h] using hm x h (f a x)
    · simp [rows, h]
  let cover (a) := (starts a).biUnion (rows a)
  have hc : ∀ a ∈ (univ : Finset A), (cover a).card ≤ L * 12 := by
    intro a _
    refine card_biUnion_le.trans ?_
    exact (sum_le_card_nsmul _ _ 12 (fun x _ => bound a x)).trans
      (Nat.mul_le_mul_right _ (hload a z))
  refine le_trans (card_le_card (t := univ.biUnion cover) ?_) ?_
  · rintro ⟨x,y⟩ h
    obtain ⟨hxy, hz⟩ := mem_filter.mp h
    obtain ⟨hx,hy⟩ := mem_product.mp hxy
    refine mem_biUnion.mpr ⟨idx x y, mem_univ _, mem_biUnion.mpr ⟨x,
      mem_filter.mpr ⟨mem_univ _, hz⟩, ?_⟩⟩
    simp [rows, hx, hy, hi x hx y hy]
  · exact card_biUnion_le.trans (by simpa using sum_le_card_nsmul _ _ _ hc)

#print axioms half_load

end Andreev.ExactRoute
