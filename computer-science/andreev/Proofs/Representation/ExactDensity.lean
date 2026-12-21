import CollisionMass
import Mathlib.Tactic.Ring

open Finset
open scoped BigOperators

namespace Andreev.ExactRoute

/-- Count the diagonal agreements exactly and apply the cap to distinct indices. -/
theorem mass_bound {X A B : Type} [Fintype A] [DecidableEq B]
    (f : X → A → B) (S : Finset X) (d : ℕ)
    (h : ∀ i j, i ≠ j → (S.filter fun x => f x j = f x i).card ≤ d) :
    ∑ x ∈ S, Word.mass (f x) ≤ Fintype.card A * (S.card + (Fintype.card A - 1) * d) := by
  classical
  simp only [Word.mass, card_filter]
  rw [sum_comm]
  have total : Fintype.card A * (S.card + (Fintype.card A - 1) * d) =
      ∑ _i : A, (S.card + (Fintype.card A - 1) * d) := by simp
  rw [total]
  refine sum_le_sum fun i _ => ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ j : A, (if j = i then S.card else d) := by
      refine sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · simp [hj]
      · rw [if_neg hj, ← card_filter]
        exact h i j (Ne.symm hj)
    _ = _ := by
      rw [← sum_erase_add (s := (univ : Finset A)) _ (mem_univ i)]
      have off_diagonal :
          (∑ j ∈ (univ : Finset A).erase i, if j = i then S.card else d) =
            ∑ _j ∈ (univ : Finset A).erase i, d :=
        sum_congr rfl fun _ hj => if_neg (ne_of_mem_erase hj)
      simp [off_diagonal, card_erase_of_mem (mem_univ i), add_comm]

/-- The diagonal contributes one agreement per address for each map. -/
theorem collision_mass_le {X A : Type} [Fintype X] [DecidableEq X] [Fintype A]
    (f : A → X → X)
    (ha : ∀ i j, i ≠ j → (univ.filter fun x => f i x = f j x).card ≤ 2) :
    Word.mass (fun p : X × A => (p.1, f p.2 p.1)) ≤
      Fintype.card A * (Fintype.card X + 2 * (Fintype.card A - 1)) := by
  let pairImage : X × A → X × X := fun p => (p.1, f p.2 p.1)
  have pair_mass : Word.mass pairImage = ∑ x, Word.mass (fun i => f i x) := by
    unfold Word.mass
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
  change Word.mass pairImage ≤ _
  rw [pair_mass]
  simpa only [card_univ, Nat.mul_comm (_ - 1) 2] using
    mass_bound (fun (x : X) (i : A) => f i x) univ 2
      (fun i j hij => ha j i hij.symm)

theorem collision_mass_lt {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    (f : A → X → X) (hn : Fintype.card X = Fintype.card A + 1)
    (ha : ∀ i j, i ≠ j → (univ.filter fun x => f i x = f j x).card ≤ 2) :
    Word.mass (fun p : X × A => (p.1, f p.2 p.1)) < 3 * Fintype.card A ^ 2 := by
  calc
    _ ≤ Fintype.card A * (Fintype.card X + 2 * (Fintype.card A - 1)) :=
      collision_mass_le f ha
    _ < Fintype.card A * (3 * Fintype.card A) := by
      apply Nat.mul_lt_mul_of_pos_left _ Fintype.card_pos
      have hq : 0 < Fintype.card A := Fintype.card_pos
      omega
    _ = _ := by ring

theorem images_dense {X A : Type} [Fintype X] [DecidableEq X] [Fintype A] [Nonempty A]
    (f : A → X → X) (hn : Fintype.card X = Fintype.card A + 1)
    (ha : ∀ i j, i ≠ j → (univ.filter fun x => f i x = f j x).card ≤ 2) :
    Fintype.card X ^ 2 < 3 * ∑ x, (univ.image (fun i => f i x)).card := by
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
  have hq : 0 < Fintype.card A := Fintype.card_pos
  have total_mass := collision_mass_lt f hn ha
  have cs := Word.square_le pairImage
  rw [Fintype.card_prod, mul_pow, image_card] at cs
  have starts_pos : 0 < Fintype.card X := by omega
  have row_sum_pos : 0 < ∑ x, (row x).card := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, zero_mul] at cs
    exact (Nat.not_lt_of_ge cs) (Nat.mul_pos (pow_pos starts_pos _) (pow_pos hq _))
  have scaled :
      Fintype.card X ^ 2 * Fintype.card A ^ 2 <
        (3 * ∑ x, (row x).card) * Fintype.card A ^ 2 := by
    calc
      _ ≤ (∑ x, (row x).card) * Word.mass pairImage := cs
      _ < (∑ x, (row x).card) * (3 * Fintype.card A ^ 2) :=
        Nat.mul_lt_mul_of_pos_left total_mass row_sum_pos
      _ = _ := by rw [← mul_assoc, mul_comm 3]
  exact Nat.lt_of_mul_lt_mul_right scaled

#print axioms Andreev.ExactRoute.mass_bound
#print axioms Andreev.ExactRoute.collision_mass_le
#print axioms Andreev.ExactRoute.collision_mass_lt
#print axioms Andreev.ExactRoute.images_dense

end Andreev.ExactRoute
