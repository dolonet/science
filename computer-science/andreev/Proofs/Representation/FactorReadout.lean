import TraceReadout

/-! Readout from a trace over the base field in each residue class. -/

namespace Andreev.Digits

open Polynomial Multiplicative Andreev.CubicFiber Andreev.PowerDescent
open scoped BigOperators

variable {K E T : Type*} [Field K] [Field E] [Fintype K] [Fintype T]
  {V : Submodule (ZMod 3) (T → ZMod 3)}

/-- In the split case the product has one irreducible cubic per digit. -/
theorem exact_split_readout {x : T → K} {e : T} {χ : Kˣ →* Multiplicative (ZMod 3)}
    (B : FactorBasis x e V χ) (g : Kˣ) (hg : g ≠ g⁻¹) (h₂ : (2 : K) ≠ 0)
    (rows : Finset K) (D : ℕ) (hD : 0 < D) (hn : 6 * B.n ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card) :
    ∃ W : K[X], W.natDegree ≤ D ∧ (∀ t, W.eval t ≠ 0) ∧ W.eval (x e) = 1 ∧
      W = (∏ j, B.H j) ∧ ExactTrace (RingHom.id K) x e V χ W g rows D B splitDigitEquiv
        (fun c => plus B.H g c + minus B.H g c) := by
  let W := ∏ j, B.H j
  have hw : W.natDegree ≤ D := by
    have d (j : Fin B.n) : (B.H j).natDegree = 3 := natDegree_eq_of_degree_eq_some (B.degree j)
    apply (natDegree_prod_le Finset.univ B.H).trans
    simp only [d, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
    omega
  have hroot (t : K) : W.eval t ≠ 0 := by
    change (∏ j, B.H j).eval t ≠ 0
    rw [eval_prod]
    refine Finset.prod_ne_zero_iff.mpr fun i _ h => ?_
    have he := degree_eq_one_of_irreducible_of_root (B.irred i) (x := t) h
    rw [B.degree] at he
    exact (by decide : (3 : WithBot ℕ) ≠ 1) he
  have he : W.eval (x e) = 1 := by simp [W, eval_prod, B.anchor]
  refine ⟨W, hw, hroot, he, rfl, exact_of_digits (RingHom.id K) (RingHom.id K) x e
    (fun z => (FiniteField.pow_card z).symm) B W g False (fun h => h.elim)
    (fun h => h.elim) (fun _ => rfl) hroot he hg h₂ rows D hD hw hn hsmall hsize
    splitDigitEquiv _ ?_⟩
  rw [Polynomial.map_id]
  simp only [splitDigitEquiv_apply, RingHom.id_apply]
  exact exact_split_digits B g

theorem split_readout {x : T → K} {e : T} {χ : Kˣ →* Multiplicative (ZMod 3)}
    (B : FactorBasis x e V χ) (g : Kˣ) (hg : g ≠ g⁻¹) (h₂ : (2 : K) ≠ 0)
    (rows : Finset K) (D : ℕ) (hD : 0 < D) (hn : 6 * B.n ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card) :
    ∃ W : K[X], W.natDegree ≤ D ∧ (∀ t, W.eval t ≠ 0) ∧ W.eval (x e) = 1 ∧
      TraceReadout (RingHom.id K) x e V χ W g rows D := by
  obtain ⟨W,hw,hroot,he,_,F,read,_⟩ :=
    exact_split_readout B g hg h₂ rows D hD hn hsmall hsize
  exact ⟨W, hw, hroot, he, F, read⟩

/-- The non-split case uses both members of every conjugate pair. The
product descends and still has degree six per digit. -/
theorem exact_nonsplit_readout [Fintype E] {x : T → K} {e : T}
    {χ : Eˣ →* Multiplicative (ZMod 3)} (ι : K →+* E)
    (hE : Fintype.card E = Fintype.card K ^ 2) (hq : Fintype.card K % 3 = 2)
    (B : FactorBasis (ι ∘ x) e V χ) (g : Eˣ) (hg : g ≠ g⁻¹)
    (hgi : g ^ Fintype.card K = g⁻¹) (h₂ : (2 : E) ≠ 0)
    (rows : Finset K) (D : ℕ) (hD : 0 < D) (hn : 6 * B.n ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card) :
    ∃ W : K[X], W.natDegree ≤ D ∧ (∀ t, W.eval t ≠ 0) ∧ W.eval (x e) = 1 ∧
      ∃ σ : E →+* E, (∀ a, σ a = a ^ Fintype.card K) ∧
        W.map ι = B.conjugateProduct σ ∧
        ExactTrace ι x e V χ W g rows D B nonsplitDigitEquiv
          (fun c => plus (B.conjugateFactor σ) g (pairedDigit c) +
            minus (B.conjugateFactor σ) g (pairedDigit c)) := by
  obtain ⟨σ, hσ, hfix, _⟩ := exists_cardFrobenius ι
  have hy (t : T) : σ ((ι ∘ x) t) = (ι ∘ x) t := DFunLike.congr_fun hfix (x t)
  have hi : Function.Involutive σ := by
    intro z
    rw [hσ, hσ, ← pow_mul, ← pow_two, ← hE, FiniteField.pow_card]
  have hneg : σ (g : E) = ↑(g⁻¹ : Eˣ) := by
    rw [hσ, ← Units.val_pow_eq_pow_val, hgi]
  obtain ⟨W, hm⟩ := exists_polynomial_preimage_of_map_eq ι rfl σ hσ
    (B.conjugateProduct_map σ hE hσ)
  have hw : W.natDegree ≤ D := by
    rw [← natDegree_map ι, hm, B.conjugateProduct_natDegree σ hE hσ]
    exact hn
  have hroot (t : K) : W.eval t ≠ 0 := by
    have h := B.conjugateProduct_eval_ne_zero σ hE hσ (ι t)
    rw [← hm, eval_map, eval₂_hom] at h
    exact fun hz => h (by rw [hz, map_zero])
  have he : W.eval (x e) = 1 := by
    apply ι.injective
    rw [← eval₂_hom, ← eval_map, hm, map_one]
    change (B.conjugateProduct σ).eval ((ι ∘ x) e) = 1
    rw [FactorBasis.conjugateProduct, eval_prod]
    exact Finset.prod_eq_one fun i _ => B.conjugateFactor_anchor σ (hy e) i
  refine ⟨W, hw, hroot, he, σ, hσ, hm, exact_of_digits ι σ x e hσ B W g True (fun _ => hi)
    (fun _ => hneg) (fun h => (h trivial).elim) hroot he hg h₂ rows D hD hw hn hsmall
    hsize nonsplitDigitEquiv _ ?_⟩
  rw [hm]
  simp only [nonsplitDigitEquiv_apply]
  exact exact_paired_products B σ hE hσ hy g hneg hq

theorem nonsplit_readout [Fintype E] {x : T → K} {e : T}
    {χ : Eˣ →* Multiplicative (ZMod 3)} (ι : K →+* E)
    (hE : Fintype.card E = Fintype.card K ^ 2) (hq : Fintype.card K % 3 = 2)
    (B : FactorBasis (ι ∘ x) e V χ) (g : Eˣ) (hg : g ≠ g⁻¹)
    (hgi : g ^ Fintype.card K = g⁻¹) (h₂ : (2 : E) ≠ 0)
    (rows : Finset K) (D : ℕ) (hD : 0 < D) (hn : 6 * B.n ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card) :
    ∃ W : K[X], W.natDegree ≤ D ∧ (∀ t, W.eval t ≠ 0) ∧ W.eval (x e) = 1 ∧
      TraceReadout ι x e V χ W g rows D := by
  obtain ⟨W,hw,hroot,he,_,_,_,F,read,_⟩ :=
    exact_nonsplit_readout ι hE hq B g hg hgi h₂ rows D hD hn hsmall hsize
  exact ⟨W, hw, hroot, he, F, read⟩

#print axioms exact_split_readout
#print axioms exact_nonsplit_readout
#print axioms split_readout
#print axioms nonsplit_readout

end Andreev.Digits
