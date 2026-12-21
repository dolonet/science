import Plane

open scoped BigOperators

namespace DG285.Plane

open Polynomial

variable {F K : Type} [Field F] [Fintype F] [Field K] [Fintype K]

/-- Multiplication by a nonzero element permutes the nonzero elements. -/
private theorem pow_card_eq {L : Type} [Field L] [Fintype L] (x : L) :
    x ^ Fintype.card L = x := by
  classical
  by_cases hx : x = 0
  · rw [hx, zero_pow Fintype.card_ne_zero]
  let S := (Finset.univ : Finset L).erase 0
  have hS (y : L) : y ∈ S ↔ y ≠ 0 := by simp [S]
  have hproduct : (∏ y ∈ S, x * y) = ∏ y ∈ S, y := by
    refine Finset.prod_bij' (fun y _ => x * y) (fun y _ => x⁻¹ * y) ?_ ?_ ?_ ?_ ?_
    · intro y hy
      exact (hS _).2 (mul_ne_zero hx ((hS _).1 hy))
    · intro y hy
      exact (hS _).2 (mul_ne_zero (inv_ne_zero hx) ((hS _).1 hy))
    · intro y _
      exact inv_mul_cancel_left₀ hx y
    · intro y _
      exact mul_inv_cancel_left₀ hx y
    · intros
      rfl
  have hnonzero : (∏ y ∈ S, y) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun y hy => (hS y).1 hy)
  have hpow : x ^ S.card = 1 := by
    apply mul_right_cancel₀ hnonzero
    rw [Finset.pow_card_mul_prod, one_mul]
    exact hproduct
  have hcard : S.card + 1 = Fintype.card L := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card L := Fintype.card_pos
    omega
  rw [← hcard, pow_succ, hpow, one_mul]

/-- The roots of `X^(q²) - X` cannot exhaust the larger field. -/
private theorem exists_outside (q : ℕ) (hq : 1 < q)
    (hc : Fintype.card K = q ^ 4) :
    ∃ γ : K, γ ^ (q ^ 2) ≠ γ := by
  classical
  by_contra! h
  have hq2 : 1 < q ^ 2 := Nat.one_lt_pow (by decide) hq
  let p : K[X] := X ^ (q ^ 2) - X
  have hdeg : p.natDegree = q ^ 2 := by
    have hlt : (X : K[X]).natDegree < (X ^ (q ^ 2) : K[X]).natDegree := by
      simpa only [natDegree_X, natDegree_X_pow] using hq2
    exact (natDegree_sub_eq_left_of_natDegree_lt hlt).trans (natDegree_X_pow _)
  have hp : p ≠ 0 := ne_zero_of_natDegree_gt (hdeg.symm ▸ hq2)
  have hcard : (Finset.univ : Finset K).card ≤ p.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x _
    apply (mem_roots hp).2
    simp [p, h x]
  rw [Finset.card_univ, hc, hdeg] at hcard
  exact (not_le_of_gt (Nat.pow_lt_pow_right hq (by decide : 2 < 4))) hcard

/-- The two conjugates have a sum and product fixed by the second iterate.
If the first iterate fixes both, it must send the first conjugate to one of the two. -/
private theorem exists_intermediate (σ : K →+* K)
    (hfour : ∀ x, σ (σ (σ (σ x))) = x)
    (γ : K) (hγ : σ (σ γ) ≠ γ) :
    ∃ ω : K, σ ω ≠ ω ∧ σ (σ ω) = ω := by
  let δ := σ (σ γ)
  have hδ : σ (σ δ) = γ := hfour γ
  have hsum : σ (σ (γ + δ)) = γ + δ := by
    simp only [map_add, hδ]
    exact add_comm δ γ
  have hprod : σ (σ (γ * δ)) = γ * δ := by
    simp only [map_mul, hδ]
    exact mul_comm δ γ
  by_cases hs : σ (γ + δ) = γ + δ
  · by_cases hp : σ (γ * δ) = γ * δ
    · exfalso
      have hfactor : (σ γ - γ) * (σ γ - δ) = 0 := by
        calc
          (σ γ - γ) * (σ γ - δ) = σ γ * σ γ - (γ + δ) * σ γ + γ * δ := by ring
          _ = σ γ * σ γ - σ (γ + δ) * σ γ + σ (γ * δ) := by rw [hs, hp]
          _ = 0 := by simp only [map_add, map_mul]; ring
      have hfixed : σ γ = γ := by
        rcases mul_eq_zero.mp hfactor with h | h
        · exact sub_eq_zero.mp h
        · exact (σ.injective (sub_eq_zero.mp h)).symm
      exact hγ ((congrArg σ hfixed).trans hfixed)
    · exact ⟨γ * δ, hp, hprod⟩
  · exact ⟨γ + δ, hs, hsum⟩

/-- Construct the witnesses used in D.1 from the embedding, cardinality, and
additivity of the cardinal power. -/
noncomputable def buildTower (emb : F →+* K)
    (hc : Fintype.card K = Fintype.card F ^ 4)
    (hadd : ∀ x y : K, (x + y) ^ Fintype.card F =
      x ^ Fintype.card F + y ^ Fintype.card F) : Tower F K := by
  let q := Fintype.card F
  have hq : 1 < q := Fintype.one_lt_card
  let σ : K →+* K :=
    { toFun := fun x => x ^ q
      map_one' := one_pow q
      map_mul' := fun x y => mul_pow x y q
      map_zero' := zero_pow Fintype.card_ne_zero
      map_add' := hadd }
  have hσ2 (x : K) : σ (σ x) = x ^ (q ^ 2) := by
    change (x ^ q) ^ q = x ^ (q ^ 2)
    rw [← pow_mul, sq]
  have hσ4 (x : K) : σ (σ (σ (σ x))) = x := by
    rw [hσ2, hσ2, ← pow_mul, ← pow_add, ← hc]
    exact pow_card_eq x
  have hout := exists_outside q hq hc
  let γ := Classical.choose hout
  have hγ : σ (σ γ) ≠ γ := by
    rw [hσ2]
    exact Classical.choose_spec hout
  have hint := exists_intermediate σ hσ4 γ hγ
  let ω := Classical.choose hint
  exact
    { emb := emb
      σ := σ
      pow := fun _ => rfl
      fix := fun x => by
        change emb x ^ Fintype.card F = emb x
        rw [← map_pow, pow_card_eq]
      ω := ω
      moving := (Classical.choose_spec hint).1
      square := (Classical.choose_spec hint).2
      γ := γ
      outside := hγ }

#print axioms buildTower

end DG285.Plane
