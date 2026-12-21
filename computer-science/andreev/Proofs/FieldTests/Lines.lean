import Mathlib.Algebra.Polynomial.Roots

open scoped BigOperators

namespace DG285.Lines

open Polynomial

variable {K : Type*} [Field K]

/-- A nonzero univariate polynomial has at most its natural degree many
distinct zeros in a finite set. -/
private theorem card_le_natDegree_of_eval_zero (p : K[X]) (A : Finset K)
    (hp : p ≠ 0) (h : ∀ a ∈ A, p.eval a = 0) : A.card ≤ p.natDegree := by
  apply card_le_degree_of_subset_roots
  intro a ha
  exact (mem_roots hp).2 (h a (Finset.mem_val.1 ha))

/-- The nondegenerate line test: more than `m * d` distinct parameters
and at most `m` possible values force a degree-`d` polynomial to be constant. -/
theorem eq_C_of_small_image (p : K[X]) (A V : Finset K) {d m : ℕ}
    (hdeg : p.natDegree ≤ d) (hvalues : ∀ a ∈ A, p.eval a ∈ V)
    (hV : V.card ≤ m) (hA : m * d < A.card) :
    ∃ v ∈ V, p = C v := by
  classical
  by_contra hn
  have hfiber (v : K) (hv : v ∈ V) :
      (A.filter fun a => p.eval a = v).card ≤ d := by
    have hp : p - C v ≠ 0 := fun h => hn ⟨v, hv, sub_eq_zero.mp h⟩
    calc
      _ ≤ (p - C v).natDegree := by
        apply card_le_natDegree_of_eval_zero _ _ hp
        intro a ha
        simp [(Finset.mem_filter.mp ha).2 ]
      _ ≤ d := by simpa only [natDegree_sub_C] using hdeg
  apply (Nat.not_le_of_lt hA)
  calc
    A.card = ∑ v ∈ V, (A.filter fun a => p.eval a = v).card :=
      Finset.card_eq_sum_card_fiberwise hvalues
    _ ≤ ∑ _v ∈ V, d := Finset.sum_le_sum hfiber
    _ = V.card * d := by simp
    _ ≤ m * d := Nat.mul_le_mul_right d hV

/-- Agreement at more than `D` distinct addresses determines a polynomial
of degree at most `D`. In D.1 the address count is `s * P`. -/
theorem eq_of_agreement (p q : K[X]) (A : Finset K) {D : ℕ}
    (hp : p.natDegree ≤ D) (hq : q.natDegree ≤ D) (hcard : D < A.card)
    (heval : ∀ a ∈ A, p.eval a = q.eval a) : p = q := by
  by_contra hne
  apply (Nat.not_le_of_lt hcard)
  calc
    A.card ≤ (p - q).natDegree := by
      apply card_le_natDegree_of_eval_zero _ _ (sub_ne_zero.mpr hne)
      intro a ha
      simp [heval a ha]
    _ ≤ D := by simpa only [max_self] using natDegree_sub_le_of_le hp hq

/-- Uniqueness from the `s * P` points on the selected parallel lines.
The embedding assigns each coordinate pair its distinct field address. -/
theorem eq_on_selected_lines {F : Type*} (coords : F × F ↪ K)
    (selected all : Finset F) {s P : ℕ} (hselected : selected.card = s)
    (hall : all.card = P) (hs : 0 < s) (hP : 0 < P) (p q : K[X])
    (hp : p.natDegree ≤ P * (s - 1)) (hq : q.natDegree ≤ P * (s - 1))
    (heval : ∀ a ∈ selected, ∀ b ∈ all, p.eval (coords (a, b)) = q.eval (coords (a, b))) :
    p = q := by
  apply eq_of_agreement p q ((selected ×ˢ all).map coords) hp hq
  · rw [Finset.card_map, Finset.card_product, hselected, hall, Nat.mul_comm s P]
    exact Nat.mul_lt_mul_of_pos_left (Nat.sub_lt hs Nat.one_pos) hP
  · intro x hx
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_map.mp hx
    have h := Finset.mem_product.mp hab
    exact heval a h.1 b h.2

/-- The two digits of an exponent use base `P`. -/
noncomputable def digitPolynomial (P : ℕ) (c : ℕ → ℕ → K) : K[X] :=
  ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range P, monomial (i + P * j) (c i j)

private theorem coeff_digitPolynomial {P i j : ℕ} (c : ℕ → ℕ → K)
    (hi : i < P) (hj : j < P) :
    (digitPolynomial P c).coeff (i + P * j) = c i j := by
  classical
  have hP : 0 < P := Nat.zero_lt_of_lt hi
  have hindex {a b : ℕ} (ha : a < P) (h : a + P * b = i + P * j) :
      a = i ∧ b = j := by
    constructor
    · simpa only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hi]
        using congrArg (· % P) h
    · simpa only [Nat.add_mul_div_left _ _ hP, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hi,
        zero_add] using congrArg (· / P) h
  simp only [digitPolynomial, finset_sum_coeff, coeff_monomial]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb
      exact if_neg (fun h => hb (hindex hi h).2)
    · exact fun h => (h (Finset.mem_range.mpr hj)).elim
  · intro a ha hai
    apply Finset.sum_eq_zero
    intro b _
    exact if_neg (fun h => hai (hindex (Finset.mem_range.mp ha) h).1)
  · exact fun h => (h (Finset.mem_range.mpr hi)).elim

private theorem natDegree_digitPolynomial_le (P : ℕ) (c : ℕ → ℕ → K) :
    (digitPolynomial P c).natDegree ≤ (P - 1) + P * (P - 1) := by
  unfold digitPolynomial
  apply natDegree_sum_le_of_forall_le
  intro i hi
  apply natDegree_sum_le_of_forall_le
  intro j hj
  have hi' := Finset.mem_range.mp hi
  have hj' := Finset.mem_range.mp hj
  exact (natDegree_monomial_le _).trans
    (Nat.add_le_add (by omega) (Nat.mul_le_mul_left P (by omega)))

/-- Frobenius fixes the values of the digit polynomial on enough addresses,
so its coefficients are invariant under Frobenius followed by transposition. -/
theorem digit_symmetry (P : ℕ) (c : ℕ → ℕ → K) (σ : K →+* K) (A : Finset K)
    (hpow : ∀ x : K, σ x = x ^ P) (hinvol : ∀ x ∈ A, σ (σ x) = x)
    (hfixed : ∀ x ∈ A, σ ((digitPolynomial P c).eval x) = (digitPolynomial P c).eval x)
    (hcard : (P - 1) + P * (P - 1) < A.card) :
    ∀ i < P, ∀ j < P, c j i = σ (c i j) := by
  let c' : ℕ → ℕ → K := fun i j => σ (c j i)
  have heval (x : K) (hx : x ∈ A) :
      (digitPolynomial P c).eval x = (digitPolynomial P c').eval x := by
    calc
      _ = σ ((digitPolynomial P c).eval x) := (hfixed x hx).symm
      _ = _ := by
        simp only [digitPolynomial, eval_finset_sum, eval_monomial, map_sum, map_mul, map_pow]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        dsimp [c']
        rw [pow_add (σ x), pow_mul (σ x), ← hpow (σ x), hinvol x hx,
          hpow x, pow_add x, pow_mul x, mul_comm ((x ^ P) ^ j)]
  have heq := eq_of_agreement _ _ A (natDegree_digitPolynomial_le P c)
    (natDegree_digitPolynomial_le P c') hcard heval
  intro i hi j hj
  have h := congrArg (fun p : K[X] => p.coeff (j + P * i)) heq
  simpa only [coeff_digitPolynomial c hj hi, coeff_digitPolynomial c' hj hi, c'] using h

/-- The degree cap bounds the high digit. Symmetry gives the same bound
on the low digit of every nonzero term. -/
theorem digit_support {P s : ℕ} (c : ℕ → ℕ → K) (σ : K →+* K)
    (hs : 0 < s) (hdeg : (digitPolynomial P c).natDegree ≤ P * (s - 1))
    (hsym : ∀ i < P, ∀ j < P, c j i = σ (c i j)) :
    ∀ i < P, ∀ j < P, c i j ≠ 0 → i < s ∧ j < s := by
  have high (i : ℕ) (hi : i < P) (j : ℕ) (hj : j < P) (hn : c i j ≠ 0) : j < s := by
    have hc : (digitPolynomial P c).coeff (i + P * j) ≠ 0 := by
      rwa [coeff_digitPolynomial c hi hj]
    have hbound := (le_natDegree_of_ne_zero hc).trans hdeg
    have hj0 : j ≤ s - 1 := by
      by_contra h
      have hh := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge h) (Nat.zero_lt_of_lt hi)
      omega
    omega
  intro i hi j hj hn
  have hswap : c j i ≠ 0 := by
    rw [hsym i hi j hj]
    exact (map_ne_zero σ).2 hn
  exact ⟨high j hj i hi hswap, high i hi j hj hn⟩

/-- Rewrite the two digit powers along a line using affine polynomials
`f` and `g` for the address and its Frobenius image. The support bound
here is the square of side `s` obtained from digit symmetry. -/
theorem exists_line_polynomial (s P : ℕ) (c : ℕ → ℕ → K)
    (f g : K[X]) (A : Finset K) (hf : f.natDegree ≤ 1) (hg : g.natDegree ≤ 1)
    (hfrob : ∀ a ∈ A, f.eval a ^ P = g.eval a) :
    ∃ r : K[X], r.natDegree ≤ 2 * (s - 1) ∧
      ∀ a ∈ A, r.eval a =
        ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, c i j * f.eval a ^ (i + P * j) := by
  classical
  refine ⟨∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, C (c i j) * (f ^ i * g ^ j),
    ?_, ?_⟩
  · apply natDegree_sum_le_of_forall_le
    intro i hi
    apply natDegree_sum_le_of_forall_le
    intro j hj
    have hi' := Finset.mem_range.mp hi
    have hj' := Finset.mem_range.mp hj
    calc
      _ ≤ (f ^ i * g ^ j).natDegree := natDegree_C_mul_le _ _
      _ ≤ i + j := natDegree_mul_le_of_le
        (by simpa only [mul_one] using natDegree_pow_le_of_le i hf)
        (by simpa only [mul_one] using natDegree_pow_le_of_le j hg)
      _ ≤ 2 * (s - 1) := by omega
  · intro a ha
    simp only [eval_finset_sum, eval_mul, eval_C, eval_pow, pow_add, pow_mul, hfrob a ha]

private theorem digit_degree_bound_lt {P : ℕ} (hP : 0 < P) :
    (P - 1) + P * (P - 1) < P * P := by
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have h := Nat.mul_le_mul_right P (Nat.succ_le_of_lt hP)
  simp only [Nat.one_mul] at h
  omega

/-- Every polynomial of degree below `P²` has the two-digit expansion. -/
theorem eq_digitPolynomial (p : K[X]) {P : ℕ} (hP : 0 < P)
    (hdeg : p.natDegree < P * P) :
    p = digitPolynomial P (fun i j => p.coeff (i + P * j)) := by
  apply Polynomial.ext
  intro n
  by_cases hn : n < P * P
  · have hi := Nat.mod_lt n hP
    have hj := (Nat.div_lt_iff_lt_mul hP).2 hn
    have hindex := Nat.mod_add_div n P
    have hc := coeff_digitPolynomial (fun i j => p.coeff (i + P * j)) hi hj
    simpa only [hindex] using hc.symm
  · have hnp := Nat.le_of_not_gt hn
    rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hdeg hnp),
      coeff_eq_zero_of_natDegree_lt
        (lt_of_lt_of_le ((natDegree_digitPolynomial_le P _).trans_lt
          (digit_degree_bound_lt hP)) hnp)]

private theorem eval_digitPolynomial_eq_truncated {P s : ℕ} (c : ℕ → ℕ → K)
    (hsp : s ≤ P) (hsupport : ∀ i < P, ∀ j < P, c i j ≠ 0 → i < s ∧ j < s)
    (x : K) :
    (digitPolynomial P c).eval x =
      ∑ i ∈ Finset.range s, ∑ j ∈ Finset.range s, c i j * x ^ (i + P * j) := by
  simp only [digitPolynomial, eval_finset_sum, eval_monomial]
  have hsub := Finset.range_mono hsp
  calc
    _ = ∑ i ∈ Finset.range P, ∑ j ∈ Finset.range s, c i j * x ^ (i + P * j) := by
      apply Finset.sum_congr rfl
      intro i hi
      symm
      apply Finset.sum_subset hsub
      intro j hj hjs
      have hz : c i j = 0 := by
        by_contra hn
        exact hjs (Finset.mem_range.mpr
          (hsupport i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) hn).2)
      simp [hz]
    _ = _ := by
      symm
      apply Finset.sum_subset hsub
      intro i hi his
      apply Finset.sum_eq_zero
      intro j hj
      have hz : c i j = 0 := by
        by_contra hn
        exact his (Finset.mem_range.mpr
          (hsupport i (Finset.mem_range.mp hi) j (Finset.mem_range.mp (hsub hj)) hn).1)
      simp [hz]

/-- D.1 line constancy from the ambient tests, a degree cap, and the
restriction to a finite set of values on the line. The two affine polynomials
parametrize the address and its Frobenius image on the tested parameters. -/
theorem constant_on_line (p f g : K[X]) {P s m : ℕ} (σ : K →+* K)
    (ambient parameters values : Finset K)
    (hs : 0 < s) (hsp : s ≤ P) (hdeg : p.natDegree ≤ P * (s - 1))
    (hpow : ∀ x : K, σ x = x ^ P) (hinvol : ∀ x ∈ ambient, σ (σ x) = x)
    (hfixed : ∀ x ∈ ambient, σ (p.eval x) = p.eval x)
    (hambient : P * P ≤ ambient.card)
    (hf : f.natDegree ≤ 1) (hg : g.natDegree ≤ 1)
    (hfrob : ∀ a ∈ parameters, f.eval a ^ P = g.eval a)
    (hvalues : ∀ a ∈ parameters, p.eval (f.eval a) ∈ values)
    (hvaluesCard : values.card ≤ m) (hparameterCard : m * (2 * (s - 1)) < parameters.card) :
    ∃ v ∈ values, ∀ a ∈ parameters, p.eval (f.eval a) = v := by
  have hP := lt_of_lt_of_le hs hsp
  have hdeg' := hdeg.trans_lt
    (Nat.mul_lt_mul_of_pos_left (lt_of_lt_of_le (Nat.sub_lt hs Nat.one_pos) hsp) hP)
  let c : ℕ → ℕ → K := fun i j => p.coeff (i + P * j)
  have heq : p = digitPolynomial P c := eq_digitPolynomial p hP hdeg'
  have hsym := digit_symmetry P c σ ambient hpow hinvol
    (by simpa only [← heq] using hfixed) ((digit_degree_bound_lt hP).trans_le hambient)
  have hsupport := digit_support c σ hs (by simpa only [← heq] using hdeg) hsym
  obtain ⟨r, hrdeg, hreval⟩ := exists_line_polynomial s P c f g parameters hf hg hfrob
  have hrestr (a : K) (ha : a ∈ parameters) : r.eval a = p.eval (f.eval a) :=
    (hreval a ha).trans ((eval_digitPolynomial_eq_truncated c hsp hsupport _).symm.trans
      (congrArg (fun q : K[X] => q.eval (f.eval a)) heq.symm))
  obtain ⟨v, hv, hr⟩ := eq_C_of_small_image r parameters values hrdeg
    (fun a ha => (hrestr a ha).symm ▸ hvalues a ha) hvaluesCard hparameterCard
  exact ⟨v, hv, fun a ha => by simpa only [hr, eval_C] using (hrestr a ha).symm⟩

#print axioms eq_C_of_small_image
#print axioms eq_of_agreement
#print axioms eq_on_selected_lines
#print axioms digit_symmetry
#print axioms digit_support
#print axioms exists_line_polynomial
#print axioms eq_digitPolynomial
#print axioms constant_on_line

end DG285.Lines
