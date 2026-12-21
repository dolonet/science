import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Algebra

namespace Andreev.PowerDescent

open Polynomial

variable {K E : Type*} [Field K] [Field E]

/-- Every solution of x^q = x in an extension lies in the image of the
base field of order q. The image already accounts for all q roots. -/
theorem exists_preimage_of_pow_card_eq [Fintype K] (ι : K →+* E)
    {x : E} (hx : x ^ Fintype.card K = x) : ∃ v, ι v = x := by
  classical
  let P : Polynomial E := X ^ Fintype.card K - X
  have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero E Fintype.one_lt_card
  have hPd : P.natDegree = Fintype.card K :=
    FiniteField.X_pow_card_sub_X_natDegree_eq E Fintype.one_lt_card
  let base : Finset E := Finset.univ.map ⟨ι, ι.injective⟩
  have hroot (y : E) : y ∈ P.roots.toFinset ↔ y ^ Fintype.card K = y := by
    rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
    simp [P, sub_eq_zero]
  have hsub : base ⊆ P.roots.toFinset := by
    intro y hy
    obtain ⟨v, _, rfl⟩ := Finset.mem_map.mp hy
    exact (hroot (ι v)).mpr (by rw [← map_pow, FiniteField.pow_card])
  have hcard : P.roots.toFinset.card ≤ base.card := by
    calc
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := Polynomial.card_roots' _
      _ = base.card := by rw [hPd]; simp [base]
  have heq : base = P.roots.toFinset := Finset.eq_of_subset_of_card_le hsub hcard
  have hxbase : x ∈ base := heq ▸ (hroot x).mpr hx
  obtain ⟨v, _, hv⟩ := Finset.mem_map.mp hxbase
  exact ⟨v, hv⟩

/-- Raising to the order of the finite base field is a ring endomorphism
of every extension. Its fixed elements are exactly those in the base field. -/
theorem exists_cardFrobenius [Fintype K] (ι : K →+* E) :
    ∃ σ : E →+* E, (∀ x, σ x = x ^ Fintype.card K) ∧ σ.comp ι = ι ∧
      (∀ x, σ x = x → ∃ v, ι v = x) := by
  obtain ⟨p, hp⟩ := CharP.exists K
  letI : CharP K p := hp
  letI : CharP E p := charP_of_injective_ringHom ι.injective p
  obtain ⟨n, hpprime, hcard⟩ := FiniteField.card K p
  letI : Fact p.Prime := ⟨hpprime⟩
  let σ : E →+* E := iterateFrobenius E p n
  have hσ (x : E) : σ x = x ^ Fintype.card K := by
    change x ^ (p ^ (n : ℕ)) = x ^ Fintype.card K
    rw [hcard]
  refine ⟨σ, hσ, ?_, ?_⟩
  · ext v
    rw [RingHom.comp_apply, hσ, ← map_pow, FiniteField.pow_card]
  · intro x hx
    exact exists_preimage_of_pow_card_eq ι ((hσ x).symm.trans hx)

/-- Simultaneous fixation or inversion of the two units fixes both the
square of the anchor difference and the normalized local difference. -/
theorem descend_unit_discriminant (ι : K →+* E) (σ : E →+* E)
    (hfix : σ.comp ι = ι) (hdesc : ∀ x, σ x = x → ∃ v, ι v = x)
    (γ u : Eˣ) (w : K)
    (h : (σ (γ : E) = (γ : E) ∧ σ (u : E) = (u : E)) ∨
      (σ (γ : E) = ↑(γ⁻¹ : Eˣ) ∧ σ (u : E) = ↑(u⁻¹ : Eˣ))) :
    ∃ d v : K, ι d = ((γ : E) - ↑(γ⁻¹ : Eˣ)) ^ 2 ∧
      ι v = ι w * ((u : E) - ↑(u⁻¹ : Eˣ)) / ((γ : E) - ↑(γ⁻¹ : Eˣ)) := by
  let ν : E := (γ : E) - ↑(γ⁻¹ : Eˣ)
  let δ : E := (u : E) - ↑(u⁻¹ : Eˣ)
  have hinv (z : Eˣ) : σ (↑(z⁻¹ : Eˣ) : E) = (σ (z : E))⁻¹ := by
    rw [Units.val_inv_eq_inv_val, map_inv₀]
  have hboth : (σ ν = ν ∧ σ δ = δ) ∨ (σ ν = -ν ∧ σ δ = -δ) := by
    rcases h with ⟨hγ, hu⟩ | ⟨hγ, hu⟩
    · left
      simp only [ν, δ, map_sub, hinv]
      rw [hγ, hu, Units.val_inv_eq_inv_val, Units.val_inv_eq_inv_val]
      exact ⟨rfl, rfl⟩
    · right
      simp only [ν, δ, map_sub, hinv]
      rw [hγ, hu]
      simp only [Units.val_inv_eq_inv_val, inv_inv, neg_sub, and_self]
  have hf : σ (ι w) = ι w := DFunLike.congr_fun hfix w
  have hsquare : σ (ν ^ 2) = ν ^ 2 := by
    rw [map_pow]
    rcases hboth with ⟨hν, _⟩ | ⟨hν, _⟩
    · rw [hν]
    · rw [hν, neg_sq]
  have hratio : σ (ι w * δ / ν) = ι w * δ / ν := by
    rw [map_div₀, map_mul, hf]
    rcases hboth with ⟨hν, hδ⟩ | ⟨hν, hδ⟩
    · rw [hν, hδ]
    · rw [hν, hδ, mul_neg, neg_div_neg_eq]
  obtain ⟨d, hd⟩ := hdesc _ hsquare
  obtain ⟨v, hv⟩ := hdesc _ hratio
  exact ⟨d, v, hd, hv⟩

#print axioms exists_preimage_of_pow_card_eq
#print axioms exists_cardFrobenius
#print axioms descend_unit_discriminant

end Andreev.PowerDescent
