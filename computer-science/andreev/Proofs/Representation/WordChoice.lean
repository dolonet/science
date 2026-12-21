import BitStrings
import CollisionMass

namespace Andreev.Word

open Finset Polynomial
open scoped Classical
noncomputable section

variable {K : Type} [Field K] [Fintype K]

theorem many_parameters (m : ℕ) (hq : 2 + 4*m^2 ≤ Fintype.card K) :
    ∃ S : Finset K, Fintype.card K ≤ 2 * S.card ∧
      ∀ u ∈ S, u ≠ 0 ∧ ∀ i, 0 < i → i < m → u^(2*i) ≠ 1 := by
  let R (i : ℕ) := nthRootsFinset (2*i) K
  let bad := ({0} : Finset K) ∪ (range m).biUnion R
  have hc : bad.card ≤ 1 + m*(2*m) := by
    refine (card_union_le _ _).trans (Nat.add_le_add (by simp) ?_)
    apply card_biUnion_le.trans
    have hi (i : ℕ) (h : i ∈ range m) : (R i).card ≤ 2*m := by
      dsimp only [R, nthRootsFinset]
      exact (Multiset.toFinset_card_le _).trans
        ((card_nthRoots _ _).trans (Nat.mul_le_mul_left _ (mem_range.mp h).le))
    simpa using sum_le_card_nsmul _ _ _ hi
  refine ⟨badᶜ, ?_, ?_⟩
  · rw [card_compl]
    rw [show m*(2*m) = 2*m^2 by ring] at hc
    omega
  · intro u hu
    have hh := mem_compl.mp hu
    refine ⟨fun he => hh (mem_union_left _ (mem_singleton.mpr he)), ?_⟩
    intro i hi hm he
    exact hh (mem_union_right _ (mem_biUnion.mpr
      ⟨i, mem_range.mpr hm, (mem_nthRootsFinset (by omega : 0 < 2*i)).mpr he⟩))

theorem enough_images (w : K ↪ List Bool) (L : ℕ) (hl : 1 ≤ L)
    (hlen : ∀ i, (w i).length = L) (hq : 2 + 4*(10*L)^2 ≤ Fintype.card K) :
    ∃ u : K, u ≠ 0 ∧ (∀ i, 0 < i → i < 10*L → u^(2*i) ≠ 1) ∧
      Fintype.card K ≤ 10*L * (univ.image fun i => point (bits u (w i))).card := by
  obtain ⟨S, hsize, hS⟩ := many_parameters (10*L) hq
  let q := Fintype.card K
  let f (u i : K) := point (bits u (w i))
  have h : ∑ u ∈ S, mass (f u) ≤ q * (S.card + q * (4*L)) := by
    apply mass_bound
    intro i j hij
    have he := bit_collisions (K := K) ((hlen j).trans (hlen i).symm)
      (w.injective.ne (Ne.symm hij))
    rw [hlen] at he
    exact (card_le_card (filter_subset_filter _ (subset_univ S))).trans he
  have hb : ∑ u ∈ S, mass (f u) ≤ ∑ _u ∈ S, q * (10*L) := by
    refine h.trans ?_
    rw [sum_const, smul_eq_mul, mul_left_comm S.card q]
    apply Nat.mul_le_mul_left
    calc
      _ ≤ S.card * L + (2*S.card)*(4*L) :=
        Nat.add_le_add (Nat.le_mul_of_pos_right _ hl) (Nat.mul_le_mul_right _ hsize)
      _ ≤ _ := by nlinarith
  obtain ⟨u, hu, hsum⟩ := exists_le_of_sum_le (card_pos.mp (by omega)) hb
  refine ⟨u, (hS u hu).1, (hS u hu).2, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Fintype.card_pos (α := K))
  rw [← sq]
  refine (square_le (f u)).trans ((Nat.mul_le_mul_left _ hsum).trans ?_)
  dsimp only [q, f]
  exact le_of_eq (by ac_rfl)

#print axioms many_parameters
#print axioms enough_images

end
end Andreev.Word
