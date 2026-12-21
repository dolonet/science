import ParityCube

namespace DG29

open Polynomial Andreev Andreev.Projection
open scoped BigOperators

noncomputable section

variable {K : Type} [Field K] {n : ℕ}

private def parityBasis (x : Fin n ↪ K) (i : Fin n) : K[X] :=
  rootProduct ((Finset.univ.erase i).map x)

private theorem parityBasis_degree (x : Fin n ↪ K) (i : Fin n) :
    (parityBasis x i).natDegree = n - 1 := by
  simp [parityBasis, natDegree_rootProduct, Finset.card_erase_of_mem]

private theorem parityBasis_monic (x : Fin n ↪ K) (i : Fin n) :
    (parityBasis x i).Monic := by
  unfold parityBasis rootProduct
  exact monic_prod_of_monic _ _ (fun j _ => monic_X_sub_C j)

/-- An unnormalized Lagrange basis has weight one in the top coefficient
and a node-dependent nonzero evaluation at its own node. -/
def parityWeights (x : Fin n ↪ K) (i : Fin n) : K :=
  (parityBasis x i).eval (x i)

theorem parityWeights_eq_product (x : Fin n ↪ K) (i : Fin n) :
    parityWeights x i = ∏ j ∈ Finset.univ.erase i, (x i - x j) := by
  simp [parityWeights, parityBasis, rootProduct, eval_prod, Finset.prod_map]

theorem parityWeights_ne_zero (x : Fin n ↪ K) (i : Fin n) : parityWeights x i ≠ 0 := by
  intro h
  obtain ⟨j, hj, he⟩ := Finset.mem_map.mp ((eval_rootProduct_eq_zero_iff _ _).mp h)
  exact (Finset.mem_erase.mp hj).1 (x.injective he)

private theorem eval_parityBasis_ne (x : Fin n ↪ K) {i j : Fin n} (h : i ≠ j) :
    (parityBasis x i).eval (x j) = 0 :=
  (eval_rootProduct_eq_zero_iff _ _).mpr
    (Finset.mem_map.mpr ⟨j, Finset.mem_erase.mpr ⟨Ne.symm h, Finset.mem_univ _⟩, rfl⟩)

private def parityInterpolant (x : Fin n ↪ K) (z : Fin n → Bool) : K[X] :=
  ∑ i, if z i then parityBasis x i else 0

private theorem parityInterpolant_degree (x : Fin n ↪ K) (z : Fin n → Bool) :
    (parityInterpolant x z).natDegree ≤ n - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro i _
  split <;> simp [parityBasis_degree]

private theorem eval_parityInterpolant (x : Fin n ↪ K) (z : Fin n → Bool) (i : Fin n) :
    (parityInterpolant x z).eval (x i) = if z i then parityWeights x i else 0 := by
  rw [parityInterpolant, eval_finset_sum, Finset.sum_eq_single i]
  · cases h : z i <;> simp [h, parityWeights]
  · intro j _ hj
    cases h : z j <;> simp [h, eval_parityBasis_ne x hj]
  · simp

private theorem leading_parityInterpolant (x : Fin n ↪ K) (z : Fin n → Bool) :
    (parityInterpolant x z).coeff (n - 1) = ((Finset.univ.filter (fun i => z i = true)).card : K) := by
  rw [parityInterpolant, finset_sum_coeff, ← Finset.sum_boole (α := K) (fun i => z i = true) Finset.univ]
  apply Finset.sum_congr rfl
  intro i _
  rw [← parityBasis_degree x i]
  cases h : z i <;> simp [h, (parityBasis_monic x i).coeff_natDegree]

private theorem eq_on_nodes {f g : K[X]} (x : Fin n ↪ K)
    (hf : f.natDegree < n) (hg : g.natDegree < n)
    (he : ∀ i, f.eval (x i) = g.eval (x i)) : f = g := by
  by_contra hn
  have hp : f - g ≠ 0 := sub_ne_zero.mpr hn
  have hc : (Finset.univ.map x).card ≤ (f - g).natDegree := by
    apply card_le_degree_of_subset_roots
    intro a ha
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp (Finset.mem_val.mp ha)
    exact (mem_roots hp).mpr (by simp [he i])
  simp only [Finset.card_map, Finset.card_univ, Fintype.card_fin] at hc
  exact (not_le_of_gt ((natDegree_sub_le f g).trans_lt (max_lt hf hg))) hc

theorem parityInterpolation_explicit [CharP K 2] (hn : 2 ≤ n) (x : Fin n ↪ K)
    (z : Fin n → Bool) :
    evenWord z ↔ ∃ f : BoundedPolynomial K (n - 2),
      ∀ i, f.val.eval (x i) = if z i then parityWeights x i else 0 := by
  have htop : (parityInterpolant x z).coeff (n - 1) = 0 ↔ evenWord z := by
    rw [leading_parityInterpolant, CharP.cast_eq_zero_iff K 2, Nat.dvd_iff_mod_eq_zero]
    rfl
  constructor
  · intro hz
    refine ⟨⟨parityInterpolant x z, ?_⟩, eval_parityInterpolant x z⟩
    have hdeg := parityInterpolant_degree x z
    by_contra hbad
    have he : (parityInterpolant x z).natDegree = n - 1 := by omega
    have hh := htop.mpr hz
    rw [← he, coeff_natDegree, leadingCoeff_eq_zero] at hh
    simp [hh] at he
    omega
  · rintro ⟨f, hf⟩
    have hP := parityInterpolant_degree x z
    have he : f.val = parityInterpolant x z :=
      eq_on_nodes x (by omega) (by omega) (fun i => (hf i).trans (eval_parityInterpolant x z i).symm)
    apply htop.mp
    rw [← he]
    exact coeff_eq_zero_of_natDegree_lt (by omega)

theorem parityInterpolation [CharP K 2] (hn : 2 ≤ n) (x : Fin n ↪ K) :
    ∃ d : Fin n → K, (∀ i, d i ≠ 0) ∧
      ∀ z : Fin n → Bool, evenWord z ↔
        ∃ f : BoundedPolynomial K (n - 2), ∀ i, f.val.eval (x i) = if z i then d i else 0 :=
  ⟨parityWeights x, parityWeights_ne_zero x, parityInterpolation_explicit hn x⟩

/-- With only the n data rows and a cap of at least n - 1, every assignment
of symbols can be interpolated. No selection of distinct binary symbols
on those rows can then enforce parity. -/
theorem parityRows_all_symbols {k : ℕ} (hk : n - 1 ≤ k)
    (x : Fin n ↪ K) (value : Fin n → K) :
    ∃ f : BoundedPolynomial K k, ∀ i, f.val.eval (x i) = value i := by
  let f := ∑ i, C (value i / parityWeights x i) * parityBasis x i
  have hdeg : f.natDegree ≤ n - 1 := by
    apply natDegree_sum_le_of_forall_le
    intro i _
    exact (natDegree_C_mul_le _ _).trans (parityBasis_degree x i).le
  refine ⟨⟨f, hdeg.trans hk⟩, fun i => ?_⟩
  dsimp only [f]
  rw [eval_finset_sum, Finset.sum_eq_single i]
  · rw [eval_mul, eval_C]
    change value i / parityWeights x i * parityWeights x i = value i
    exact div_mul_cancel₀ _ (parityWeights_ne_zero x i)
  · intro j _ hj
    rw [eval_mul, eval_parityBasis_ne x hj, mul_zero]
  · simp

/-- Use k + 2 - n further rows as forced zeros. All other rows are free.
The data positions remain the image of the supplied embedding. -/
theorem parityInterpolation_padded [CharP K 2] [Fintype K] {k : ℕ}
    (hn : 2 ≤ n) (hk : n - 2 ≤ k) (hq : k + 2 ≤ Fintype.card K) (x : Fin n ↪ K) :
    ∃ (Z : Finset K) (d : Fin n → K),
      Disjoint (Finset.univ.map x) Z ∧ Z.card = k + 2 - n ∧
      (∀ i, d i ≠ 0) ∧ ∀ z : Fin n → Bool, evenWord z ↔
        ∃ f : BoundedPolynomial K k,
          (∀ a ∈ Z, f.val.eval a = 0) ∧
          ∀ i, f.val.eval (x i) = if z i then d i else 0 := by
  classical
  let U := Finset.univ.map x
  have hc : U.card = n := by simp [U]
  have hroom : k - (n - 2) ≤ Fintype.card K - U.card := by omega
  obtain ⟨Z, hd, hz, _⟩ := exists_padding U (fun _ => Set.univ) hk hroom
  let scale := fun i => (rootProduct Z).eval (x i)
  have hs : ∀ i, scale i ≠ 0 := by
    intro i hi
    have hu : x i ∈ U := Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩
    exact Finset.disjoint_left.mp hd hu ((eval_rootProduct_eq_zero_iff _ _).mp hi)
  have hcap : Z.card + (n - 2) = k := by omega
  let d := fun i => scale i * parityWeights x i
  refine ⟨Z, d, hd, (show Z.card = k + 2 - n by omega),
    fun i => mul_ne_zero (hs i) (parityWeights_ne_zero x i), fun z => ?_⟩
  have hscale (i : Fin n) : scale i * (if z i then parityWeights x i else 0) =
      if z i then d i else 0 := by cases h : z i <;> simp [h, d]
  constructor
  · intro h
    obtain ⟨f, hf⟩ := (parityInterpolation_explicit hn x z).mp h
    have hdeg : (rootProduct Z * f.val).natDegree ≤ k := by
      exact natDegree_mul_le.trans (natDegree_rootProduct Z ▸
        hcap ▸ Nat.add_le_add_left f.property Z.card)
    refine ⟨⟨rootProduct Z * f.val, hdeg⟩, ?_, ?_⟩
    · intro a ha
      simp only [eval_mul, (eval_rootProduct_eq_zero_iff Z a).mpr ha, zero_mul]
    · intro i
      rw [eval_mul, hf]
      exact hscale i
  · rintro ⟨f, hzeros, hf⟩
    obtain ⟨g, hg⟩ := rootProduct_dvd_of_vanishing Z f.val hzeros
    have hdeg : g.natDegree ≤ n - 2 := by
      by_cases hg0 : g = 0
      · simp [hg0]
      · have hb := f.property
        rw [hg, natDegree_mul (rootProduct_ne_zero Z) hg0, natDegree_rootProduct] at hb
        omega
    apply (parityInterpolation_explicit hn x z).mpr
    refine ⟨⟨g, hdeg⟩, fun i => mul_left_cancel₀ (hs i) ?_⟩
    have hi := hf i
    rw [hg, eval_mul] at hi
    exact hi.trans (hscale i).symm

#print axioms parityInterpolation_explicit
#print axioms parityInterpolation
#print axioms parityInterpolation_padded
#print axioms parityRows_all_symbols

end
end DG29
