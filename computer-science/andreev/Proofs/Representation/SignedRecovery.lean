import Sign
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.PrincipalIdealDomain

/-! Polynomial recognition for the signed-difference construction. -/
namespace DG285.SignedRecovery
open Polynomial UniqueFactorizationMonoid
open scoped BigOperators

variable {K E : Type*} [Field K] [Field E]

/-- A rational square relation, in its cleared-denominator form, already
has a polynomial square root. No coprimality assumption is needed. -/
theorem square_of_cleared_denominator (D num den : K[X]) (hden : den ≠ 0)
    (h : num ^ 2 = D * den ^ 2) : ∃ U : K[X], U ^ 2 = D := by
  classical
  by_cases hn : num = 0
  · have hd : D = 0 := by
      exact (mul_eq_zero.mp (by simpa [hn] using h.symm)).resolve_right (pow_ne_zero 2 hden)
    exact ⟨0, by simp [hd]⟩
  have hdvd : den ^ 2 ∣ num ^ 2 := Dvd.intro D (by rw [h, mul_comm])
  have hle := (dvd_iff_normalizedFactors_le_normalizedFactors
    (pow_ne_zero 2 hden) (pow_ne_zero 2 hn)).mp hdvd
  simp only [normalizedFactors_pow, Multiset.le_iff_count, Multiset.count_nsmul] at hle
  have hle' : normalizedFactors den ≤ normalizedFactors num :=
    Multiset.le_iff_count.mpr fun a => by have := hle a; omega
  obtain ⟨U, hU⟩ := (dvd_iff_normalizedFactors_le_normalizedFactors hden hn).mpr hle'
  refine ⟨U, mul_left_cancel₀ (pow_ne_zero 2 hden) ?_⟩
  rw [hU, mul_pow, mul_comm D (den ^ 2)] at h
  exact h

/-- Clearing denominators inside a fraction field yields the preceding
polynomial criterion. The statement applies to any model of K(X). -/
theorem square_of_fraction_square {L : Type*} [Field L] [Algebra K[X] L]
    [IsFractionRing K[X] L] (D : K[X]) (r : L)
    (h : r ^ 2 = algebraMap K[X] L D) : ∃ U : K[X], U ^ 2 = D := by
  obtain ⟨⟨num, den⟩, hden⟩ := IsLocalization.surj (nonZeroDivisors K[X]) r
  apply square_of_cleared_denominator D num den.val (nonZeroDivisors.ne_zero den.property)
  apply IsFractionRing.injective K[X] L
  simp only [map_pow, map_mul]
  rw [← hden, mul_pow, h]

/-- A square root of the discriminant gives actual polynomial factors,
without any choice of ordering at individual test rows. -/
noncomputable def splitRoots (W Z V : E[X]) (h₂ : (2 : E) ≠ 0)
    (hV : V ^ 2 = Z ^ 2 - 4 * W ^ 2) : DG285.Sign.Roots W Z := by
  let half : E[X] := C (2 : E)⁻¹
  have hh : half * 2 = 1 := by
    change C (2 : E)⁻¹ * C (2 : E) = C 1
    rw [← C_mul, inv_mul_cancel h₂]
  refine ⟨half * (Z + V), half * (Z - V), ?_, ?_⟩
  · calc
      _ = (half * 2) * Z := by ring
      _ = Z := by rw [hh, one_mul]
  · have hd : Z ^ 2 - V ^ 2 = 4 * W ^ 2 := by rw [hV]; ring
    calc
      _ = half ^ 2 * (Z ^ 2 - V ^ 2) := by ring
      _ = (half * 2)^2 * W ^ 2 := by rw [hd]; ring
      _ = W ^ 2 := by rw [hh, one_pow, one_mul]

theorem splitRoots_normalized (W Z V : E[X]) (h₂ : (2 : E) ≠ 0)
    (hV : V ^ 2 = Z ^ 2 - 4 * W ^ 2) (x₀ : E)
    (hW : W.eval x₀ = 1) (hZ : Z.eval x₀ = 2) :
    let r := splitRoots W Z V h₂ hV
    r.first.eval x₀ = 1 ∧ r.second.eval x₀ = 1 := by
  have hv := congrArg (eval x₀) hV
  simp only [eval_pow, eval_sub, eval_mul, eval_ofNat, hW, hZ] at hv
  have hz : (V.eval x₀)^2 = 0 := by rw [hv]; ring
  have hvzero : V.eval x₀ = 0 := (pow_eq_zero hz)
  simp [splitRoots, hZ, hvzero, inv_mul_cancel h₂]

variable (ι : K →+* E)

/-- The base-field discriminant, divided by the square of the descent scalar.
The parameter d is the base-field value of that square. -/
noncomputable def discriminant (W Z : K[X]) (d : K) : K[X] :=
  C d⁻¹ * (Z ^ 2 - 4 * W ^ 2)

theorem discriminant_degree (W Z : K[X]) (d : K) {D : ℕ}
    (hW : W.natDegree ≤ D) (hZ : Z.natDegree ≤ D) :
    (discriminant W Z d).natDegree ≤ 2 * D := by
  unfold discriminant
  by_cases h : d = 0
  · simp [h]
  rw [natDegree_C_mul (inv_ne_zero h)]
  apply (natDegree_sub_le _ _).trans
  apply max_le
  · exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hZ)
  · have hc : natDegree (4 : K[X]) = 0 := by
      change natDegree (C (4 : K)) = 0
      exact natDegree_C _
    exact natDegree_mul_le.trans (by
      rw [hc, zero_add]
      exact natDegree_pow_le.trans (Nat.mul_le_mul_left _ hW))

/-- The descended square root yields roots over the ambient coefficient field. -/
noncomputable def splitDiscriminant (W Z : K[X]) (d : K) (ν : E)
    (hν : ν ≠ 0) (hd : ι d = ν ^ 2) (h₂ : (2 : E) ≠ 0)
    (U : K[X]) (hU : U ^ 2 = discriminant W Z d) :
    DG285.Sign.Roots (W.map ι) (Z.map ι) := by
  refine splitRoots _ _ (C ν * U.map ι) h₂ ?_
  have h := congrArg (mapRingHom ι) hU
  simp only [map_pow, coe_mapRingHom] at h
  rw [mul_pow, h]
  have hi : C (ι d) * C ((ι d)⁻¹) = (1 : E[X]) := by
    rw [← C_mul, mul_inv_cancel (by rw [hd]; exact pow_ne_zero 2 hν), C_1]
  rw [discriminant, Polynomial.map_mul, map_C, map_inv₀, ← C_pow, ← hd, ← mul_assoc, hi, one_mul]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat]

theorem splitDiscriminant_normalized (W Z : K[X]) (d : K) (ν : E)
    (hν : ν ≠ 0) (hd : ι d = ν ^ 2) (h₂ : (2 : E) ≠ 0)
    (U : K[X]) (hU : U ^ 2 = discriminant W Z d) (x₀ : K)
    (hW : W.eval x₀ = 1) (hZ : Z.eval x₀ = 2) :
    let r := splitDiscriminant ι W Z d ν hν hd h₂ U hU
    r.first.eval (ι x₀) = 1 ∧ r.second.eval (ι x₀) = 1 := by
  unfold splitDiscriminant
  apply splitRoots_normalized
  · rw [eval_map, eval₂_at_apply, hW, map_one]
  · rw [eval_map, eval₂_at_apply, hZ, map_ofNat]

/-- The nontrivial automorphism exchanges the same two global roots. It fixes
all base-field coefficients and negates the descent scalar. -/
theorem splitDiscriminant_conjugate (W Z : K[X]) (d : K) (ν : E)
    (hν : ν ≠ 0) (hd : ι d = ν ^ 2) (h₂ : (2 : E) ≠ 0)
    (U : K[X]) (hU : U ^ 2 = discriminant W Z d) (σ : E →+* E)
    (hfix : σ.comp ι = ι) (hneg : σ ν = -ν) :
    let r := splitDiscriminant ι W Z d ν hν hd h₂ U hU
    r.first.map σ = r.second := by
  change (C (2 : E)⁻¹ * (Z.map ι + C ν * U.map ι)).map σ =
    C (2 : E)⁻¹ * (Z.map ι - C ν * U.map ι)
  simp only [Polynomial.map_mul, Polynomial.map_add, map_C, map_inv₀,
    map_ofNat, map_map, hfix, hneg, C_neg, neg_mul, sub_eq_add_neg]

private theorem eval_discriminant (W Z : K[X]) (d : K) (x : K) :
    (discriminant W Z d).eval x = d⁻¹ * (Z.eval x ^ 2 - 4 * W.eval x ^ 2) := by
  simp [discriminant]

/-- At each successful row, if the normalized root difference descends to K,
then the discriminant has there the square of that base-field value. -/
theorem local_discriminant_square (W Z : K[X]) (d : K) (ν : E)
    (hd : ι d = ν ^ 2) (x : K) (u : Eˣ) (v : K)
    (htest : ι (Z.eval x) = ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ)))
    (hv : ι v = ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) / ν) :
    (discriminant W Z d).eval x = v ^ 2 := by
  apply ι.injective
  simp only [eval_discriminant, map_mul, map_inv₀, map_sub, map_pow, map_ofNat, hv, htest, hd]
  rw [div_pow, div_eq_mul_inv]
  have hu : (u : E) * ↑(u⁻¹ : Eˣ) = 1 := by simp
  have hc : (ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ))) ^ 2 -
      4 * ι (W.eval x) ^ 2 =
      (ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ))) ^ 2 := by
    calc
      _ = (ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ))) ^ 2 +
          4 * ι (W.eval x)^2 * ((u : E) * ↑(u⁻¹ : Eˣ) - 1) := by ring
      _ = _ := by rw [hu, sub_self, mul_zero, add_zero]
  rw [hc, mul_comm]

/-- The quadratic extension local norm test ensures descent: conjugation
negates both the numerator and denominator of the normalized difference. -/
theorem local_discriminant_fixed (W : K[X]) (ν : E)
    (x : K) (u : Eˣ) (σ : E →+* E) (hfix : σ.comp ι = ι)
    (hneg : σ ν = -ν) (hu : σ (u : E) = ↑(u⁻¹ : Eˣ)) :
    σ (ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) / ν) =
      ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) / ν := by
  have hf (w : K) : σ (ι w) = ι w := DFunLike.congr_fun hfix w
  have hi : σ (↑(u⁻¹ : Eˣ) : E) = (u : E) := by
    rw [Units.val_inv_eq_inv_val, map_inv₀, hu, Units.val_inv_eq_inv_val, inv_inv]
  simp only [map_div₀, map_mul, map_sub, hneg, hf, hu, hi]
  rw [← neg_sub, mul_neg, neg_div_neg_eq]

/-- The nonzero character on the anchor ensures the discriminant itself is
nonzero, so its zero rows can be discarded using the degree bound. -/
theorem anchor_discriminant_ne_zero (W Z : K[X]) (d : K) (ν : E)
    (hν : ν ≠ 0) (hd : ι d = ν ^ 2) (x : K) (u : Eˣ) (v : K)
    (htest : ι (Z.eval x) = ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ)))
    (hv : ι v = ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) / ν)
    (hw : W.eval x ≠ 0) (χ : Eˣ →* Multiplicative (ZMod 3))
    (hχ : Multiplicative.toAdd (χ u) ≠ 0) :
    (discriminant W Z d).eval x ≠ 0 := by
  intro hz
  have hs := local_discriminant_square ι W Z d ν hd x u v htest hv
  have hvzero : v = 0 := pow_eq_zero (hs.symm.trans hz)
  have he : (u : E) = ↑(u⁻¹ : Eˣ) := by
    apply sub_eq_zero.mp
    have hz' : ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) = 0 := by
      have h := (div_eq_iff hν).mp hv.symm
      simpa [hvzero] using h
    exact (mul_eq_zero.mp hz').resolve_left
      (fun he' => hw (ι.injective (he'.trans (map_zero ι).symm)))
  have hu : u = u⁻¹ := Units.ext he
  let value := Multiplicative.toAdd (χ u)
  have hself : value = -value := calc
    value = Multiplicative.toAdd (χ (u⁻¹)) :=
      congrArg (fun t => Multiplicative.toAdd (χ t)) hu
    _ = -value := by simp [value, map_inv, toAdd_inv]
  have hzero (a : Fin 3) : (show ZMod 3 from a) = -(show ZMod 3 from a) →
      (show ZMod 3 from a) = 0 := by
    fin_cases a <;> decide
  exact hχ (hzero value hself)

/-- At most the natural degree of a nonzero polynomial can be discarded
when keeping only nonzero successes in a finite row set. -/
theorem count_after_removing_roots (D : K[X]) (hD : D ≠ 0) (rows : Finset K)
    [DecidableEq K] :
    rows.card ≤ (rows.filter (fun x => D.eval x ≠ 0)).card + D.natDegree := by
  have hr : (rows.filter (fun x => D.eval x = 0)).card ≤ D.natDegree := by
    apply card_le_degree_of_subset_roots
    intro x hx
    exact (mem_roots hD).mpr (Finset.mem_filter.mp (Finset.mem_val.mp hx)).2
  have h := Finset.filter_card_add_filter_neg_card_eq_card (s := rows) (fun x => D.eval x = 0)
  have hh : (rows.filter (fun x => ¬ D.eval x = 0)).card =
      (rows.filter (fun x => D.eval x ≠ 0)).card := by
    congr 1
  rw [hh] at h
  omega

/-- The interface to the scalar square-test estimate. After removing zeros,
each counted local test is a nonzero square in the base field. The estimate
supplies a fraction-field square; the resulting roots are polynomials. -/
theorem split_of_local_count [DecidableEq K] {L : Type*} [Field L] [Algebra K[X] L]
    [IsFractionRing K[X] L] (W Z : K[X]) (d : K) (ν : E)
    (hν : ν ≠ 0) (hd : ι d = ν ^ 2) (h₂ : (2 : E) ≠ 0)
    (rows : Finset K) (D threshold : ℕ) (hW : W.natDegree ≤ D) (hZ : Z.natDegree ≤ D)
    (hsize : threshold + 2 * D < rows.card)
    (hne : discriminant W Z d ≠ 0)
    (hlocal : ∀ x ∈ rows, ∃ (u : Eˣ) (v : K),
      ι (Z.eval x) = ι (W.eval x) * ((u : E) + ↑(u⁻¹ : Eˣ)) ∧
      ι v = ι (W.eval x) * ((u : E) - ↑(u⁻¹ : Eˣ)) / ν)
    (estimate : ∀ P : K[X], P ≠ 0 → P.natDegree ≤ 2 * D → ∀ S : Finset K,
      threshold < S.card → (∀ x ∈ S, ∃ v : K, v ≠ 0 ∧ P.eval x = v ^ 2) →
      ∃ r : L, r ^ 2 = algebraMap K[X] L P) :
    Nonempty (DG285.Sign.Roots (W.map ι) (Z.map ι)) := by
  let Δ := discriminant W Z d
  let S := rows.filter (fun x => Δ.eval x ≠ 0)
  have hdeg : Δ.natDegree ≤ 2 * D := discriminant_degree W Z d hW hZ
  have hc : rows.card ≤ S.card + Δ.natDegree := count_after_removing_roots Δ hne rows
  have hS : threshold < S.card := by omega
  obtain ⟨r, hr⟩ := estimate Δ hne hdeg S hS (by
    intro x hx
    obtain ⟨hxrows, hxne⟩ := Finset.mem_filter.mp hx
    obtain ⟨u, v, hu, hv⟩ := hlocal x hxrows
    have hs := local_discriminant_square ι W Z d ν hd x u v hu hv
    refine ⟨v, ?_, hs⟩
    intro hvzero
    exact hxne (by simp [hs, hvzero]))
  obtain ⟨U, hU⟩ := square_of_fraction_square Δ r hr
  exact ⟨splitDiscriminant ι W Z d ν hν hd h₂ U hU⟩

#print axioms square_of_cleared_denominator
#print axioms square_of_fraction_square
#print axioms splitRoots_normalized
#print axioms discriminant_degree
#print axioms splitDiscriminant
#print axioms splitDiscriminant_normalized
#print axioms splitDiscriminant_conjugate
#print axioms local_discriminant_square
#print axioms local_discriminant_fixed
#print axioms anchor_discriminant_ne_zero
#print axioms count_after_removing_roots
#print axioms split_of_local_count

end DG285.SignedRecovery
