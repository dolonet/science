import Mathlib.Algebra.Polynomial.Roots

/-! Section 4, forced division on the retained rows U with new zero rows Z. -/
namespace Andreev
open Polynomial
open scoped BigOperators

variable {K : Type*} [Field K]
noncomputable section

/-- Each element occurs once in this product, including when the set is empty. -/
def rootProduct (Z : Finset K) : K[X] := ∏ z ∈ Z, (X - C z)

theorem rootProduct_ne_zero (Z : Finset K) : rootProduct Z ≠ 0 :=
  (monic_prod_of_monic Z _ (fun z _ => monic_X_sub_C z)).ne_zero

theorem natDegree_rootProduct (Z : Finset K) : (rootProduct Z).natDegree = Z.card :=
  natDegree_multiset_prod_X_sub_C_eq_card Z.val

theorem eval_rootProduct_eq_zero_iff (Z : Finset K) (x : K) :
    (rootProduct Z).eval x = 0 ↔ x ∈ Z := by
  classical
  simp [rootProduct, eval_prod, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem rootProduct_dvd_of_vanishing (Z : Finset K) (H : K[X])
    (h : ∀ z ∈ Z, H.eval z = 0) : rootProduct Z ∣ H := by
  apply Finset.prod_dvd_of_coprime
  · intro a _ b _ hab
    exact pairwise_coprime_X_sub_C Function.injective_id hab
  · exact fun z hz => dvd_iff_isRoot.mpr (h z hz)

/-- Solutions on the old rows. The natural degree convention includes zero at every cap. -/
def Old (U : Finset K) (S : K → Set K) (k : ℕ) (P : K[X]) : Prop :=
  P.natDegree ≤ k ∧ ∀ x ∈ U, P.eval x ∈ S x

variable [DecidableEq K]

/-- Every field element indexes one row, including those outside the constrained sets. -/
def paddedRow (U Z : Finset K) (S : K → Set K) (x : K) : Set K :=
  if x ∈ U then (fun y => (rootProduct Z).eval x * y) '' S x
  else if x ∈ Z then {0}
  else Set.univ

def Padded (U Z : Finset K) (S : K → Set K) (D : ℕ) (H : K[X]) : Prop :=
  H.natDegree ≤ D ∧ ∀ x, H.eval x ∈ paddedRow U Z S x

theorem padded_mul_iff (U Z : Finset K) (hUZ : Disjoint U Z)
    (S : K → Set K) (k : ℕ) (P : K[X]) :
    Padded U Z S (Z.card + k) (rootProduct Z * P) ↔ Old U S k P := by
  constructor
  · rintro ⟨hd, hr⟩
    constructor
    · by_cases hp : P = 0
      · simp [hp]
      · rwa [natDegree_mul (rootProduct_ne_zero Z) hp, natDegree_rootProduct,
          Nat.add_le_add_iff_left] at hd
    · intro x hx
      have hn : (rootProduct Z).eval x ≠ 0 := fun h =>
        Finset.disjoint_left.mp hUZ hx ((eval_rootProduct_eq_zero_iff Z x).mp h)
      have hrx := hr x
      simp only [paddedRow, if_pos hx, eval_mul, Set.mem_image] at hrx
      obtain ⟨y, hy, he⟩ := hrx
      exact mul_left_cancel₀ hn he ▸ hy
  · rintro ⟨hd, hr⟩
    constructor
    · have h := @natDegree_mul_le K _ (rootProduct Z) P
      rw [natDegree_rootProduct] at h
      exact h.trans (Nat.add_le_add_left hd _)
    · intro x
      rw [eval_mul, paddedRow]
      by_cases hx : x ∈ U
      · exact (if_pos hx).symm ▸ ⟨_, hr x hx, rfl⟩
      · rw [if_neg hx]
        by_cases hz : x ∈ Z
        · simp [hz, (eval_rootProduct_eq_zero_iff Z x).mpr hz]
        · simp [hz]

theorem existsUnique_old_of_padded (U Z : Finset K) (hUZ : Disjoint U Z)
    (S : K → Set K) (k : ℕ) {H : K[X]} (hH : Padded U Z S (Z.card + k) H) :
    ∃! P : K[X], Old U S k P ∧ rootProduct Z * P = H := by
  have vanishes : ∀ z ∈ Z, H.eval z = 0 := by
    intro z hz
    have hu := Finset.disjoint_left.mp hUZ.symm hz
    simpa [paddedRow, hu, hz] using hH.2 z
  obtain ⟨P, rfl⟩ := rootProduct_dvd_of_vanishing Z H vanishes
  exact ⟨P, ⟨(padded_mul_iff U Z hUZ S k P).mp hH, rfl⟩,
    fun _ h => mul_left_cancel₀ (rootProduct_ne_zero Z) h.2⟩

/-- The bijection itself, with multiplication by the displayed product as forward map. -/
def paddingEquiv (U Z : Finset K) (hUZ : Disjoint U Z) (S : K → Set K) (k : ℕ) :
    {P : K[X] // Old U S k P} ≃ {H : K[X] // Padded U Z S (Z.card + k) H} :=
  Equiv.ofBijective
    (fun P => ⟨rootProduct Z * P.val, (padded_mul_iff U Z hUZ S k P).mpr P.property⟩)
    ⟨fun _ _ h => Subtype.ext (mul_left_cancel₀ (rootProduct_ne_zero Z) (congrArg Subtype.val h)),
      fun H => by
        obtain ⟨P, ⟨hp, he⟩, _⟩ := existsUnique_old_of_padded U Z hUZ S k H.property
        exact ⟨⟨P, hp⟩, Subtype.ext he⟩⟩

/-- The numerical bound in the paper suffices to select all the distinct padding roots. -/
theorem exists_padding [Fintype K] (U : Finset K) (S : K → Set K) {k D : ℕ}
    (hk : k ≤ D) (hroom : D - k ≤ Fintype.card K - U.card) :
    ∃ Z : Finset K, Disjoint U Z ∧ Z.card = D - k ∧
      Nonempty ({P : K[X] // Old U S k P} ≃ {H : K[X] // Padded U Z S D H}) := by
  rw [← Finset.card_compl] at hroom
  obtain ⟨Z, hsub, hc⟩ := Finset.le_card_iff_exists_subset_card.mp hroom
  have hUZ : Disjoint U Z :=
    Finset.disjoint_left.mpr fun _ hu hz => (Finset.mem_compl.mp (hsub hz)) hu
  refine ⟨Z, hUZ, hc, ?_⟩
  have hd : Z.card + k = D := by rw [hc, Nat.sub_add_cancel hk]
  rw [← hd]
  exact ⟨paddingEquiv U Z hUZ S k⟩

#print axioms existsUnique_old_of_padded
#print axioms paddingEquiv
#print axioms exists_padding
end
end Andreev
