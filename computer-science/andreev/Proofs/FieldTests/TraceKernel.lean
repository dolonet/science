import TraceKernelSums
import TraceKernelSelector

open Polynomial
open scoped BigOperators Classical

namespace DG29.TraceKernel

variable {K : Type*} [Field K] [Fintype K] [CharP K 2]

local instance kernelFactTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem powers_below_card {d : ℕ} (hd : 2 ≤ d) (hK : Fintype.card K = 2 ^ d)
    {j : ℕ} (hj : j ∈ Finset.range d) : 2 ^ j < Fintype.card K - 1 := by
  rw [hK]
  have he : d - 1 + 1 = d := by omega
  have hjle : j ≤ d - 1 := by
    have := Finset.mem_range.mp hj
    omega
  have hle : (2 : ℕ) ^ j ≤ 2 ^ (d - 1) := Nat.pow_le_pow_right (by decide) hjle
  have htwo : 2 ≤ (2 : ℕ) ^ (d - 1) := by
    simpa only [pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ))
      (show 1 ≤ d - 1 by omega)
  conv_rhs => rw [← he, pow_succ]
  omega

/-- A sum of simple poles that passes every external trace check has zero residues. -/
theorem residues_zero {a : ℕ} (hK : Fintype.card K = 2 ^ (2 * (a + 1)))
    {T : Finset K} (hsize : T.card ≤ 2 ^ a) {b : K → K}
    (hb : ∀ v ∉ T, traceValue (2 * (a + 1)) (∑ t ∈ T, b t / (v - t)) = 0) :
    ∀ t ∈ T, b t = 0 := by
  intro t₀ ht₀
  let A := selector T t₀ a
  have hA : A.natDegree < Fintype.card K - 1 := hK ▸ selector_degree T ht₀ a hsize
  have hi := weighted_trace (fun _ hj => powers_below_card (by omega) hK hj) hb A hA
    (fun t ht => selector_vanishes T a ht)
  have han : a ∈ Finset.range (2 * (a + 1)) := Finset.mem_range.mpr (by omega)
  have htcoeff (t : K) (ht : t ∈ T) :
      (∑ j ∈ Finset.range (2 * (a + 1)),
        b t ^ (2 ^ j) * (A.comp (X + C t)).coeff (2 ^ j)) =
        if t = t₀ then b t ^ (2 ^ a) * ((locator (T.erase t₀)).eval t₀) ^ (2 ^ (a + 1) + 1)
        else 0 := by
    by_cases h : t = t₀
    · subst t
      rw [if_pos rfl, Finset.sum_eq_single_of_mem a han]
      · rw [selector_coeff T ht₀ ht₀ a a hsize, if_pos ⟨rfl, rfl⟩]
      · intro j _ hj
        rw [selector_coeff T ht₀ ht₀ a j hsize, if_neg (fun h => hj h.2), mul_zero]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro j _
      rw [selector_coeff T ht₀ ht a j hsize, if_neg (fun h' => h h'.1), mul_zero]
  have hi' : (b t₀) ^ (2 ^ a) * ((locator (T.erase t₀)).eval t₀) ^ (2 ^ (a + 1) + 1) = 0 := by
    rw [← hi, Finset.sum_eq_single_of_mem t₀ ht₀]
    · rw [htcoeff t₀ ht₀, if_pos rfl]
    · intro t ht hn
      rw [htcoeff t ht, if_neg hn]
  have hL : (locator (T.erase t₀)).eval t₀ ≠ 0 := by simp [locator_eval_zero]
  by_contra hn
  exact mul_ne_zero (pow_ne_zero _ hn) (pow_ne_zero _ hL) hi'

/-- The Artin--Schreier construction on polynomials with the given locator. -/
noncomputable def tracePolynomial (T : Finset K) (V : K[X]) : K[X] :=
  V ^ 2 + locator T * V

private theorem tracePolynomial_eval_div (T : Finset K) (V : K[X]) {v : K} (hv : v ∉ T) :
    (tracePolynomial T V).eval v / (locator T).eval v ^ 2 =
      (V.eval v / (locator T).eval v) ^ 2 + V.eval v / (locator T).eval v := by
  have hloc : (locator T).eval v ≠ 0 := (locator_eval_zero T v).not.mpr hv
  simp only [tracePolynomial, eval_add, eval_pow, eval_mul]
  field_simp [hloc]
  ring

private theorem tracePolynomial_degree {T : Finset K} {V : K[X]} (hV : V ≠ 0)
    (hlt : V.natDegree < T.card) :
    (tracePolynomial T V).natDegree = T.card + V.natDegree := by
  have hdeg : (locator T * V).natDegree = T.card + V.natDegree := by
    rw [natDegree_mul (locator_monic T).ne_zero hV, locator_degree]
  have h : (V ^ 2).natDegree < (locator T * V).natDegree := by
    rw [hdeg, natDegree_pow]
    omega
  unfold tracePolynomial
  rw [add_comm, natDegree_add_eq_left_of_natDegree_lt h, hdeg]

private theorem sqroot_exists (x : K) : ∃ y : K, y ^ 2 = x := by
  have hInj : Function.Injective (fun y : K => y ^ 2) := by
    intro u v huv
    apply frobenius_inj K 2
    exact huv
  exact (Finite.injective_iff_surjective.mp hInj) x

private theorem trace_kernel_pos {a l : ℕ} (hK : Fintype.card K = 2 ^ (2 * (a + 1)))
    {T : Finset K} (hcard : T.card = 2 * l) (hl : 0 < l) (hsize : T.card ≤ 2 ^ a)
    {U : K[X]} (hU : U.natDegree < 3 * l) :
    (∀ v ∉ T, traceValue (2 * (a + 1)) (U.eval v / (locator T).eval v ^ 2) = 0) ↔
      ∃! Z : K[X], Z.natDegree < l ∧ U = tracePolynomial T Z := by
  constructor
  · intro htrace
    have hT : 0 < T.card := by omega
    let r := fun t => Classical.choose (sqroot_exists (U.eval t))
    obtain ⟨V, hV, hVr⟩ := interpolate T hT r
    have hvEval (t : K) (ht : t ∈ T) : V.eval t ^ 2 = U.eval t := by
      rw [hVr t ht]
      exact Classical.choose_spec (sqroot_exists (U.eval t))
    let W := U - tracePolynomial T V
    have hWT (t : K) (ht : t ∈ T) : W.eval t = 0 := by
      simp only [W, tracePolynomial, eval_sub, eval_add, eval_pow, eval_mul, hvEval t ht,
        (locator_eval_zero T t).mpr ht, zero_mul, add_zero, sub_self]
    obtain ⟨B, hB⟩ := locator_dvd T W hWT
    have hBdeg : B.natDegree < T.card := by
      by_cases hBZ : B = 0
      · simp [hBZ, hT]
      · have hb := congrArg natDegree hB
        rw [natDegree_mul (locator_monic T).ne_zero hBZ, locator_degree] at hb
        have hW : W.natDegree < 2 * T.card := by
          apply (natDegree_sub_le _ _).trans_lt
          apply max_lt (by omega)
          by_cases hVZ : V = 0
          · simp [tracePolynomial, hVZ, hT]
          · rw [tracePolynomial_degree hVZ hV]
            omega
        omega
    obtain ⟨b, hb⟩ := partialFractions T hBdeg
    have hbtrace (v : K) (hv : v ∉ T) :
        traceValue (2 * (a + 1)) (∑ t ∈ T, b t / (v - t)) = 0 := by
      rw [← hb v hv]
      have hloc : (locator T).eval v ≠ 0 := (locator_eval_zero T v).not.mpr hv
      have hWeval := congrArg (Polynomial.eval v) hB
      simp only [W, eval_sub, eval_mul] at hWeval
      have he : B.eval v / (locator T).eval v =
          U.eval v / (locator T).eval v ^ 2 -
            (tracePolynomial T V).eval v / (locator T).eval v ^ 2 := by
        rw [← sub_div, hWeval]
        field_simp [hloc]
        ring
      have ht := traceValue_artinSchreier hK (V.eval v / (locator T).eval v)
      rw [← tracePolynomial_eval_div T V hv] at ht
      have he' : B.eval v / (locator T).eval v +
          (tracePolynomial T V).eval v / (locator T).eval v ^ 2 =
          U.eval v / (locator T).eval v ^ 2 := by rw [he, sub_add_cancel]
      have hz := congrArg (traceValue (2 * (a + 1))) he'
      simpa only [traceValue_add, ht, add_zero, htrace v hv] using hz
    have hbz := residues_zero hK hsize hbtrace
    have hBE (v : K) (hv : v ∉ T) : B.eval v = 0 := by
      have h := hb v hv
      have hz : (∑ t ∈ T, b t / (v - t)) = 0 := by
        apply Finset.sum_eq_zero
        intro t ht
        rw [hbz t ht, zero_div]
      rw [hz] at h
      exact (_root_.div_eq_zero_iff.mp h).resolve_right ((locator_eval_zero T v).not.mpr hv)
    have hBZ : B = 0 := by
      by_contra hne
      let S := (Finset.univ : Finset K) \ T
      have hs : S.card ≤ B.natDegree := by
        apply card_le_degree_of_subset_roots
        intro v hv
        exact (mem_roots hne).mpr (hBE v (Finset.mem_sdiff.mp hv).2)
      have hS : S.card = Fintype.card K - T.card := by
        rw [Finset.card_sdiff (Finset.subset_univ _), Finset.card_univ]
      have he : 2 * T.card ≤ Fintype.card K := by
        rw [hK]
        have hh : (2 : ℕ) ^ (a + 1) ≤ 2 ^ (2 * (a + 1)) :=
          Nat.pow_le_pow_right (by decide) (by omega)
        rw [pow_succ] at hh
        omega
      omega
    have hUV : U = tracePolynomial T V := by
      have hz : W = 0 := by rw [hB, hBZ, mul_zero]
      exact sub_eq_zero.mp hz
    have hVsmall : V.natDegree < l := by
      by_cases hVZ : V = 0
      · simp [hVZ, hl]
      · rw [hUV, tracePolynomial_degree hVZ hV, hcard] at hU
        omega
    refine ⟨V, ⟨hVsmall, hUV⟩, ?_⟩
    intro Z hZ
    apply interpolation_unique T (lt_trans hZ.1 (by omega)) hV
    intro t ht
    have he := congrArg (Polynomial.eval t) hZ.2
    simp only [tracePolynomial, eval_add, eval_pow, eval_mul, (locator_eval_zero T t).mpr ht,
      zero_mul, add_zero, ← hvEval t ht] at he
    exact (frobenius_inj K 2) he.symm
  · rintro ⟨Z, ⟨_, rfl⟩, _⟩ v hv
    rw [tracePolynomial_eval_div T Z hv, traceValue_artinSchreier hK]

/-- Kernel of the external trace checks, including the empty address set. -/
theorem trace_kernel {m l : ℕ} (hK : Fintype.card K = 2 ^ (2 * m))
    {T : Finset K} (hcard : T.card = 2 * l) (hsize : 2 * T.card ≤ 2 ^ m)
    {U : K[X]} (hU : U.degree < (3 * l : ℕ)) :
    (∀ v ∉ T, traceValue (2 * m) (U.eval v / (locator T).eval v ^ 2) = 0) ↔
      ∃! Z : K[X], Z.degree < (l : ℕ) ∧ U = tracePolynomial T Z := by
  by_cases hl : l = 0
  · subst l
    have hUZ : U = 0 := by
      by_contra hne
      rw [degree_eq_natDegree hne] at hU
      simp at hU
    subst U
    constructor
    · intro _
      refine ⟨0, ⟨by simp, by simp [tracePolynomial]⟩, ?_⟩
      intro Z hZ
      by_contra hne
      have h := hZ.1
      rw [degree_eq_natDegree hne] at h
      simp at h
    · intro _ _ _
      simp [traceValue, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
  · have hlpos : 0 < l := Nat.pos_of_ne_zero hl
    have hdeg (V : K[X]) (n : ℕ) (hn : 0 < n) :
        V.degree < (n : WithBot ℕ) ↔ V.natDegree < n := by
      by_cases hV : V = 0
      · subst V
        rw [degree_zero, natDegree_zero]
        exact iff_of_true (WithBot.bot_lt_coe n) hn
      · rw [degree_eq_natDegree hV]
        exact WithBot.coe_lt_coe
    have hU' := (hdeg U (3 * l) (by omega)).mp hU
    cases m with
    | zero =>
      simp at hsize
      omega
    | succ a =>
      have hsize' : T.card ≤ 2 ^ a := by
        rw [pow_succ] at hsize
        omega
      simpa only [hdeg _ l hlpos] using trace_kernel_pos hK hcard hlpos hsize' hU'

#print axioms traceValue_bit
#print axioms weighted_trace
#print axioms selector_coeff
#print axioms residues_zero
#print axioms trace_kernel

end DG29.TraceKernel
