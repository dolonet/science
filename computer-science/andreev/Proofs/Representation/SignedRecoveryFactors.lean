import SignedRecovery

namespace DG285.SignedRecovery
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators Classical

variable {E J : Type*} [Field E] [Fintype J]

private theorem count_prod_power (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (s : Finset J) (c : J → ℕ) (Q : E[X]) :
    (normalizedFactors (∏ j ∈ s, H j ^ c j)).count Q =
      ∑ j ∈ s, if Q = normalize (H j) then c j else 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.sum_insert hj, normalizedFactors_mul
      (pow_ne_zero _ (hH j).ne_zero) (Finset.prod_ne_zero_iff.mpr
        fun i _ => pow_ne_zero _ (hH i).ne_zero),
      Multiset.count_add, (hH j).normalizedFactors_pow, Multiset.count_replicate, ih]

private theorem count_own (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (hinj : Function.Injective (fun j => normalize (H j))) (c : J → ℕ) (j : J) :
    (normalizedFactors (∏ i, H i ^ c i)).count (normalize (H j)) = c j := by
  classical
  rw [count_prod_power H hH]
  simp only [hinj.eq_iff]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ h
    exact if_neg (Ne.symm h)
  · simp

private theorem eq_of_associated_of_eval_one {p q : E[X]} (x₀ : E)
    (hp : p.eval x₀ = 1) (hq : q.eval x₀ = 1) (ha : Associated p q) : p = q := by
  obtain ⟨u, hu⟩ := ha
  obtain ⟨b, _, hb⟩ := isUnit_iff.mp (Units.isUnit u)
  rw [← hb] at hu
  have he := congrArg (eval x₀) hu
  simp only [eval_mul, hp, eval_C, hq, one_mul] at he
  simpa [he] using hu

/-- Each normalized factor of the square product has a unique exponent in a
normalized divisor. These exponents are the ternary digits shifted by one. -/
theorem normalized_divisor (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (hinj : Function.Injective (fun j => normalize (H j)))
    (x₀ : E) (hone : ∀ j, (H j).eval x₀ = 1) (p : E[X])
    (hp : p.eval x₀ = 1) (hdvd : p ∣ (∏ j, H j) ^ 2) :
    ∃! c : J → Fin 3, p = ∏ j, H j ^ (c j).val := by
  classical
  rw [← Finset.prod_pow] at hdvd
  have hpnz : p ≠ 0 := by intro h; simp [h] at hp
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors hpnz
    (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hH j).ne_zero)).mp hdvd
  let c : J → Fin 3 := fun j => ⟨(normalizedFactors p).count (normalize (H j)), by
    have := Multiset.le_iff_count.mp hle (normalize (H j))
    rw [count_own H hH hinj] at this
    omega⟩
  refine ⟨c, ?_, ?_⟩
  · have hq : (∏ j, H j ^ (c j).val : E[X]).eval x₀ = 1 := by
      simp [eval_prod, hone]
    apply eq_of_associated_of_eval_one x₀ hp hq
    apply (associated_iff_normalizedFactors_eq_normalizedFactors hpnz
      (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hH j).ne_zero)).mpr
    apply Multiset.ext.mpr
    intro Q
    by_cases h : ∃ j, Q = normalize (H j)
    · obtain ⟨j, rfl⟩ := h
      rw [count_own H hH hinj]
    · have hneq (j : J) : Q ≠ normalize (H j) := fun he => h ⟨j, he⟩
      have hh := Multiset.le_iff_count.mp hle Q
      simp only [count_prod_power H hH, if_neg (hneq _), Finset.sum_const_zero] at hh ⊢
      exact Nat.eq_zero_of_le_zero hh
  · intro b hb
    funext j
    apply Fin.ext
    have he := congrArg (fun q => (normalizedFactors q).count (normalize (H j))) hb
    change (normalizedFactors p).count (normalize (H j)) =
      (normalizedFactors (∏ i, H i ^ (b i).val)).count (normalize (H j)) at he
    rw [count_own H hH hinj] at he
    exact he.symm

/-- Normalized distinctness follows from the manuscript's pairwise
nonassociation, so monic normalizedFactors does not impose monicity on H. -/
theorem normalize_injective_of_nonassociated (H : J → E[X])
    (hne : ∀ i j, i ≠ j → ¬ Associated (H i) (H j)) :
    Function.Injective (fun j => normalize (H j)) := by
  intro i j h
  by_contra hij
  exact hne _ _ hij (dvd_dvd_iff_associated.mp (normalize_eq_normalize_iff.mp h))

/-- The factorization of one normalized root determines the other root's
complementary exponents. The product identity holds in the polynomial ring. -/
theorem root_exponents (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (hinj : Function.Injective (fun j => normalize (H j)))
    (x₀ : E) (hone : ∀ j, (H j).eval x₀ = 1) {Z : E[X]}
    (r : DG285.Sign.Roots (∏ j, H j) Z) (hr : r.first.eval x₀ = 1) :
    ∃! c : J → Fin 3,
      r.first = ∏ j, H j ^ (c j).val ∧ r.second = ∏ j, H j ^ (2 - (c j).val) := by
  obtain ⟨c, hc, huniq⟩ := normalized_divisor H hH hinj x₀ hone r.first hr
    (Dvd.intro r.second r.prod_eq)
  refine ⟨c, ⟨hc, ?_⟩, fun b hb => huniq b hb.1⟩
  have hn : r.first ≠ 0 := by intro h; simp [h] at hr
  apply mul_left_cancel₀ hn
  rw [r.prod_eq, ← Finset.prod_pow]
  conv_rhs => rw [hc]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro j _
  rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (c j).isLt)]

/-- Conjugate factors in the extension get complementary exponents in one
root. Here the permutation of the irreducible factors represents conjugation. -/
theorem conjugate_exponents (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (hinj : Function.Injective (fun j => normalize (H j)))
    (σ : E →+* E) (τ : J ≃ J) (hconj : ∀ j, (H j).map σ = H (τ j))
    {Z : E[X]} (r : DG285.Sign.Roots (∏ j, H j) Z)
    (hmap : r.first.map σ = r.second) (c : J → Fin 3)
    (hc : r.first = ∏ j, H j ^ (c j).val) :
    ∀ j, (c j).val + (c (τ.symm j)).val = 2 := by
  have hsecond : r.second = ∏ j, H j ^ (c (τ.symm j)).val := by
    rw [← hmap, hc]
    change mapRingHom σ (∏ j, H j ^ (c j).val) = _
    rw [map_prod]
    apply Finset.prod_equiv τ (by simp)
    intro j _
    simp [Polynomial.map_pow, hconj]
  have hprod : (∏ j, H j ^ ((c j).val + (c (τ.symm j)).val)) =
      ∏ j, H j ^ 2 := by
    simp only [pow_add, Finset.prod_mul_distrib, ← hc, ← hsecond, r.prod_eq, Finset.prod_pow]
  intro j
  have he := congrArg (fun q => (normalizedFactors q).count (normalize (H j))) hprod
  dsimp only at he
  rw [count_own H hH hinj, count_own H hH hinj] at he
  exact he

/-- Trial division by a known factor and its square determines the digit.
The proof also rules out any higher power dividing this root. -/
theorem power_dvd_iff_exponent (H : J → E[X]) (hH : ∀ j, Irreducible (H j))
    (hinj : Function.Injective (fun j => normalize (H j))) (c : J → ℕ)
    (j : J) (e : ℕ) :
    H j ^ e ∣ (∏ i, H i ^ c i) ↔ e ≤ c j := by
  constructor
  · intro hd
    have hle := (dvd_iff_normalizedFactors_le_normalizedFactors (pow_ne_zero _ (hH j).ne_zero)
      (Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hH i).ne_zero)).mp hd
    have hcount := Multiset.le_iff_count.mp hle (normalize (H j))
    rw [(hH j).normalizedFactors_pow, Multiset.count_replicate, if_pos rfl,
      count_own H hH hinj] at hcount
    exact hcount
  · intro he
    exact (pow_dvd_pow _ he).trans (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))

#print axioms normalized_divisor
#print axioms power_dvd_iff_exponent
#print axioms root_exponents
#print axioms conjugate_exponents
#print axioms normalize_injective_of_nonassociated

end DG285.SignedRecovery
