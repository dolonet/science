import OrderedProducts
import PowerRecovery
import ConjugateFactors
import RootDigits

/-! Summation identifies ordered products with passing traces. -/

namespace Andreev.Digits

open Polynomial Andreev.PowerTest Andreev.PowerDescent DG285.Sign

variable {K E : Type*} [Field K] [Field E] [Fintype K]

/-- The degree, anchor and row tests on a trace defined over the base field. -/
def Pass (ι : K →+* E) (W : K[X]) (e : K) (g : Eˣ) (rows : Finset K)
    (D : ℕ) (Z : K[X]) : Prop :=
  Z.natDegree ≤ D ∧
  ι (Z.eval e) = (g : E) + ↑(g⁻¹ : Eˣ) ∧
  ∀ x ∈ rows, ∃ u : Eˣ, SameAction (Fintype.card K) g u ∧
    ι (Z.eval x) = ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ))

private theorem eval_map_at (ι : K →+* E) (P : K[X]) (x : K) :
    (P.map ι).eval (ι x) = ι (P.eval x) := by
  rw [eval_map, eval₂_hom]

private theorem units_of_product {A B w : E} (hw : w ≠ 0) (hprod : A * B = w ^ 2) :
    ∃ u : Eˣ, (u : E) = A / w ∧ ↑(u⁻¹ : Eˣ) = B / w := by
  have hdiv : A / w * (B / w) = 1 := by
    rw [div_mul_div_comm, hprod, pow_two, div_self (mul_ne_zero hw hw)]
  have hu : A / w ≠ 0 := by
    intro hz
    rw [hz, zero_mul] at hdiv
    exact zero_ne_one hdiv
  refine ⟨Units.mk0 (A / w) hu, rfl, ?_⟩
  rw [Units.val_inv_eq_inv_val]
  apply inv_eq_of_mul_eq_one_right
  exact hdiv

/-- Each ordered factor pair gives a unique base-field trace, and the local
tests recover exactly the ordered factor pairs. -/
theorem exists_trace_bijection (ι : K →+* E) (σ : E →+* E)
    (hσ : ∀ a : E, σ a = a ^ Fintype.card K)
    (W : K[X]) (e : K) (g : Eˣ) (nonsplit : Prop)
    (hInvolutive : nonsplit → Function.Involutive σ)
    (hInverse : nonsplit → σ (g : E) = ↑(g⁻¹ : Eˣ))
    (hIdentity : ¬ nonsplit → σ = RingHom.id E)
    (hWzero : ∀ x : K, W.eval x ≠ 0) (hWe : W.eval e = 1) (hg : g ≠ g⁻¹)
    (h₂ : (2 : E) ≠ 0) (rows : Finset K) (D : ℕ) (hD : 0 < D)
    (hW : W.natDegree ≤ D)
    (hsmall : (200 : ℝ) * (D : ℝ) ≤ Real.sqrt (Fintype.card K))
    (hsize : 2 * Fintype.card K ≤ 3 * rows.card)
    (htrace : ∀ p : OrderedProducts (W.map ι) (ι e) g σ nonsplit,
      (p.p + p.m).natDegree ≤ D) :
    ∃ F : OrderedProducts (W.map ι) (ι e) g σ nonsplit ≃
        {Z : K[X] // Pass ι W e g rows D Z},
      ∀ p, (F p).val.map ι = p.p + p.m := by
  classical
  have hfix (a : K) : σ (ι a) = ι a := by
    rw [hσ, ← map_pow, FiniteField.pow_card]
  have hmap (P : K[X]) : (P.map ι).map σ = P.map ι := by
    ext n
    simp only [coeff_map, hfix]
  have hgv : (g : E) ≠ ↑(g⁻¹ : Eˣ) := fun h => hg (Units.ext h)
  let A := OrderedProducts (W.map ι) (ι e) g σ nonsplit
  have trace (p : A) : ∃ Z : K[X], Z.map ι = p.p + p.m ∧ Pass ι W e g rows D Z := by
    have hswap (hs : nonsplit) : p.m.map σ = p.p := by
      rw [← p.swap hs]
      ext n
      simp only [coeff_map]
      exact hInvolutive hs _
    have hfixed : (p.p + p.m).map σ = p.p + p.m := by
      by_cases hs : nonsplit
      · rw [Polynomial.map_add, p.swap hs, hswap hs, add_comm]
      · calc
          (p.p + p.m).map σ = (p.p + p.m).map (RingHom.id E) :=
            congrArg (fun τ => (p.p + p.m).map τ) (hIdentity hs)
          _ = p.p + p.m := Polynomial.map_id
    obtain ⟨Z, hZ⟩ := exists_polynomial_preimage_of_map_eq ι rfl σ hσ hfixed
    have hval (x : K) : ι (Z.eval x) = p.p.eval (ι x) + p.m.eval (ι x) := by
      rw [← eval_map_at ι, hZ, eval_add]
    refine ⟨Z, hZ, ?_, ?_, ?_⟩
    · rw [← Polynomial.natDegree_map ι, hZ]
      exact htrace p
    · rw [hval e, p.first, p.second]
    · intro x _
      let w := ι (W.eval x)
      have hw : w ≠ 0 := fun h => hWzero x (ι.injective (h.trans (map_zero ι).symm))
      have hp : p.p.eval (ι x) * p.m.eval (ι x) = w ^ 2 := by
        rw [← eval_mul, p.product, eval_pow, eval_map_at]
      obtain ⟨u, hu, huni⟩ := units_of_product hw hp
      refine ⟨u, ?_, ?_⟩
      · by_cases hs : nonsplit
        · have hsval : σ (p.p.eval (ι x)) = p.m.eval (ι x) := by
            rw [← eval_map_at σ, hfix, p.swap hs]
          have hsw : σ w = w := hfix (W.eval x)
          right
          refine ⟨(hσ _).symm.trans (hInverse hs), ?_⟩
          rw [← hσ, hu, huni, map_div₀, hsval, hsw]
        · left
          rw [← hσ, ← hσ, hIdentity hs]
          exact ⟨rfl, rfl⟩
      · change ι (Z.eval x) = w * ((u : E) + ↑(u⁻¹ : Eˣ))
        rw [hval, hu, huni, mul_add, mul_comm w, div_mul_cancel₀ _ hw,
          mul_comm w, div_mul_cancel₀ _ hw]
  let f (p : A) : {Z : K[X] // Pass ι W e g rows D Z} :=
    ⟨(trace p).choose, (trace p).choose_spec.2⟩
  have hf (p : A) : (f p).val.map ι = p.p + p.m := (trace p).choose_spec.1
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩, hf⟩
  · intro p r h
    have hs : p.p + p.m = r.p + r.m :=
      (hf p).symm.trans ((congrArg (fun Z => Z.val.map ι) h).trans (hf r))
    let P : Roots (W.map ι) (p.p + p.m) := ⟨p.p, p.m, rfl, p.product⟩
    let R : Roots (W.map ι) (p.p + p.m) := ⟨r.p, r.m, hs.symm, r.product⟩
    rcases P.eq_or_swap R with heq | hswap
    · exact OrderedProducts.ext p r (congrArg Roots.first heq.symm)
        (congrArg Roots.second heq.symm)
    · have h := congrArg (fun S : Roots (W.map ι) (p.p + p.m) => S.first.eval (ι e)) hswap
      change r.p.eval (ι e) = p.m.eval (ι e) at h
      rw [r.first, p.second] at h
      exact (hgv h).elim
  · rintro ⟨Z, hZ, he, hrows⟩
    have hmargin : (100 : ℝ) * ((2 * D : ℕ) : ℝ) ≤ Real.sqrt (Fintype.card K) := by
      calc
        (100 : ℝ) * ((2 * D : ℕ) : ℝ) = 200 * (D : ℝ) := by push_cast; ring
        _ ≤ _ := hsmall
    obtain ⟨r, hr, _⟩ := ordered_pair_of_local_tests ι W Z e g hgv h₂ hWe he
      rows hD hW hZ hmargin hsize hrows
    let p : A :=
      ⟨r.first, r.second, r.prod_eq, hr.1, hr.2, fun hs =>
        (r.conjugate_swap_of_anchor σ (hmap W) (hmap Z) (ι e) (hfix e) g hr.1
          (hInverse hs) hg).1⟩
    refine ⟨p, Subtype.ext ?_⟩
    exact (Polynomial.map_injective ι ι.injective) ((hf p).trans r.sum_eq)

#print axioms exists_trace_bijection

end Andreev.Digits
