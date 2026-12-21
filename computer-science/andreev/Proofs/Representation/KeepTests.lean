import Storage
import Mathlib.Data.ZMod.Algebra
import Mathlib.RingTheory.Polynomial.Basic

namespace Andreev.Trace

open Polynomial Finset
open scoped BigOperators

/-- A minimal set of linear tests supplies one independent witness per retained test. -/
private theorem select_linear_tests {L V W I : Type} [Field L] [Fintype L]
    [AddCommGroup V] [Module L V] [Fintype V] [AddCommGroup W] [Module L W] [Fintype I]
    (test : I → V →ₗ[L] W) :
    ∃ U : Finset I, Fintype.card L ^ U.card ≤ Fintype.card V ∧
      ∀ v, (∀ i, test i v = 0) ↔ ∀ i ∈ U, test i v = 0 := by
  classical
  let sufficient (U : Finset I) : Prop :=
    ∀ v, (∀ i ∈ U, test i v = 0) → ∀ i, test i v = 0
  let candidates := (univ : Finset (Finset I)).filter sufficient
  have hn : candidates.Nonempty := by
    refine ⟨univ, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro v hv i
    exact hv i (mem_univ i)
  obtain ⟨U, hU, hmin⟩ := exists_min_image candidates Finset.card hn
  have hs : sufficient U := (mem_filter.mp hU).2
  have hw (i : U) : ∃ v, (∀ j ∈ U.erase i, test j v = 0) ∧ test i v ≠ 0 := by
    have hnot : ¬ sufficient (U.erase i) := by
      intro hi
      have hle := hmin (U.erase i) (mem_filter.mpr ⟨mem_univ _, hi⟩)
      exact (not_le_of_gt (card_erase_lt_of_mem i.property)) hle
    by_contra hb
    apply hnot
    intro v hv
    apply hs v
    intro j hj
    by_cases hji : j = (i : I)
    · subst j
      by_contra hne
      exact hb ⟨v, hv, hne⟩
    · exact hv j (mem_erase.mpr ⟨hji, hj⟩)
  choose witness hwzero hwnonzero using hw
  let combine (c : U → L) : V := ∑ i, c i • witness i
  have hdiag (c : U → L) (i : U) : test i (combine c) = c i • test i (witness i) := by
    simp only [combine, map_sum, LinearMap.map_smul]
    apply sum_eq_single i
    · intro j _ hji
      have hij : (i : I) ≠ (j : I) := fun he => hji (Subtype.ext he.symm)
      rw [hwzero j i (mem_erase.mpr ⟨hij, i.property⟩), smul_zero]
    · simp
  have hinj : Function.Injective combine := by
    intro a b hab
    funext i
    have hh := congrArg (test i) hab
    rw [hdiag, hdiag] at hh
    exact (smul_left_injective L (hwnonzero i)) hh
  refine ⟨U, ?_, fun v => ⟨fun hv i _ => hv i, hs v⟩⟩
  have hcard := Fintype.card_le_of_injective combine hinj
  simpa only [Fintype.card_fun, Fintype.card_coe] using hcard

private noncomputable def traceLinear {K : Type} [Field K] {p : ℕ} [Fact p.Prime]
    [CharP K p] [Algebra (ZMod p) K] (h : ℕ) : K →ₗ[ZMod p] K where
  toFun := tr p h
  map_add' x y := by
    simp only [tr, add_pow_char_pow, sum_add_distrib]
  map_smul' a x := by
    simp only [RingHom.id_apply, tr, Algebra.smul_def, mul_pow, ← map_pow,
      ZMod.pow_card_pow, mul_sum]

/-- At most one test per prime-field dimension suffices for bounded-degree polynomials. -/
theorem keep_tests {K : Type} [Field K] [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p]
    (hq : Fintype.card K = p ^ h) (C M : K[X]) (D : ℕ) :
    ∃ U : Finset K, U.card ≤ h * (D + 1) ∧
      ∀ Z : K[X], Z.natDegree ≤ D →
        (Pass p h C (M * Z) ↔ ∀ x ∈ U, C.eval x ≠ 0 →
          tr p h ((M.eval x * Z.eval x) / C.eval x ^ p) = 0) := by
  classical
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  let V := (degreeLT K (D + 1)).restrictScalars (ZMod p)
  let coefficients : V ≃ (Fin (D + 1) → K) := (degreeLTEquiv K (D + 1)).toEquiv
  letI : Fintype V := Fintype.ofEquiv _ coefficients.symm
  let row (x : K) : V →ₗ[ZMod p] K :=
    let evaluate : K[X] →ₗ[K] K := (aeval x).toLinearMap
    let scale : K →ₗ[ZMod p] K := LinearMap.mulLeft (ZMod p) (M.eval x / C.eval x ^ p)
    (traceLinear (p := p) h).comp (scale.comp ((evaluate.restrictScalars (ZMod p)).comp V.subtype))
  have hrow (x : K) (v : V) :
      row x v = tr p h ((M.eval x * (v : K[X]).eval x) / C.eval x ^ p) := by
    change tr p h ((M.eval x / C.eval x ^ p) * (v : K[X]).eval x) = _
    rw [div_mul_eq_mul_div₀]
  obtain ⟨U, hu, he⟩ := select_linear_tests row
  have hcard : Fintype.card V = Fintype.card K ^ (D + 1) := by
    rw [Fintype.card_congr coefficients, Fintype.card_fun, Fintype.card_fin]
  rw [hcard, hq, ← pow_mul, ZMod.card] at hu
  refine ⟨U, (Nat.pow_le_pow_iff_right (Fact.out : p.Prime).one_lt).mp hu, ?_⟩
  intro Z hZ
  let v : V := ⟨Z, by
    change Z ∈ degreeLT K (D + 1)
    rw [degreeLT_succ_eq_degreeLE, mem_degreeLE]
    exact (degree_le_natDegree).trans (WithBot.coe_le_coe.mpr hZ)⟩
  have hzero (x : K) (hx : C.eval x = 0) : row x v = 0 := by
    rw [hrow, hx, zero_pow (Fact.out : p.Prime).ne_zero, div_zero]
    exact (traceLinear (K := K) (p := p) h).map_zero
  have hv := he v
  constructor
  · intro hp x hx _
    have hall (y : K) : row y v = 0 := by
      by_cases hy : C.eval y = 0
      · exact hzero y hy
      · simpa only [hrow, eval_mul] using hp y hy
    simpa only [hrow] using hv.mp hall x hx
  · intro hp x _
    have hz := hv.mpr (fun y hy => by
      by_cases hcy : C.eval y = 0
      · exact hzero y hcy
      · simpa only [hrow] using hp y hy hcy) x
    simpa only [hrow, eval_mul] using hz

#print axioms keep_tests

end Andreev.Trace
