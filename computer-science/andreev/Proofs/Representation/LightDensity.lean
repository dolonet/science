import CollisionMass
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace Andreev.Word

theorem images_dense {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    (f : A → X → X) (hn : Fintype.card X ≤ 2 * Fintype.card A)
    (ha : ∀ i j, i ≠ j → (univ.filter fun x => f i x = f j x).card ≤ 2) :
    Fintype.card X ^ 2 ≤ 4 * ∑ x, (univ.image (fun i => f i x)).card := by
  let pairImage : X × A → X × X := fun p => (p.1, f p.2 p.1)
  let row (x : X) : Finset X := univ.image fun i => f i x
  have image_card : (univ.image pairImage).card = ∑ x, (row x).card := by
    have fiber (x : X) :
        (univ.image pairImage).filter (fun p => p.1 = x) = {x} ×ˢ row x := by
      ext ⟨y, z⟩
      simp only [mem_filter, mem_image, mem_univ, true_and, Prod.exists, pairImage,
        Prod.mk.injEq, mem_product, mem_singleton, row]
      constructor
      · rintro ⟨⟨u, i, rfl, hi⟩, rfl⟩
        exact ⟨rfl, i, hi⟩
      · rintro ⟨rfl, i, hi⟩
        exact ⟨⟨y, i, rfl, hi⟩, rfl⟩
    rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := (univ : Finset X))
      (fun p _ => mem_univ p.1)]
    simp only [fiber, card_product, card_singleton, one_mul]
  have pair_mass : mass pairImage = ∑ x, mass (fun i => f i x) := by
    unfold mass
    rw [← univ_product_univ, sum_product]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro i _
    have fiber :
        (univ.filter fun p => pairImage p = pairImage (x, i)) =
          {x} ×ˢ (univ.filter fun j => f j x = f i x) := by
      ext ⟨y, j⟩
      simp only [mem_filter, mem_univ, true_and, pairImage, Prod.mk.injEq,
        mem_product, mem_singleton]
      exact and_congr_right fun h => by rw [h]
    rw [univ_product_univ, fiber, card_product, card_singleton, one_mul]
  have total_mass : mass pairImage ≤ 4 * Fintype.card A ^ 2 := by
    rw [pair_mass]
    calc
      _ ≤ Fintype.card A * (Fintype.card X + Fintype.card A * 2) := by
        simpa only [card_univ] using
          mass_bound (fun (x : X) (i : A) => f i x) univ 2
            (fun i j hij => ha j i hij.symm)
      _ ≤ Fintype.card A * (2 * Fintype.card A + Fintype.card A * 2) :=
        Nat.mul_le_mul_left _ (Nat.add_le_add_right hn _)
      _ = _ := by ring
  have cs := square_le pairImage
  rw [Fintype.card_prod, mul_pow, image_card] at cs
  have scaled :
      Fintype.card X ^ 2 * Fintype.card A ^ 2 ≤
        (4 * ∑ x, (row x).card) * Fintype.card A ^ 2 := by
    calc
      _ ≤ (∑ x, (row x).card) * mass pairImage := cs
      _ ≤ (∑ x, (row x).card) * (4 * Fintype.card A ^ 2) :=
        Nat.mul_le_mul_left _ total_mass
      _ = _ := by rw [← mul_assoc, mul_comm 4]
  exact Nat.le_of_mul_le_mul_right scaled (pow_pos Fintype.card_pos _)

#print axioms images_dense

end Andreev.Word
