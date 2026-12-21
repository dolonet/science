import TraceKernel
import Mathlib.Data.ZMod.Module
import Mathlib.RingTheory.Polynomial.Basic

open Polynomial FiniteDimensional
open scoped BigOperators Classical

namespace DG29.TraceControls

abbrev Bit := ZMod 2
local instance twoPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

variable {K : Type*} [Field K] [Fintype K] [CharP K 2] [Algebra Bit K]

/-- The inverse of Frobenius as a binary linear equivalence. -/
noncomputable def squareRoot : K ≃ₗ[Bit] K :=
  (LinearEquiv.ofBijective ((frobenius K 2).toAddMonoidHom.toZModLinearMap 2)
    (Finite.injective_iff_bijective.mp (frobenius_inj K 2))).symm

@[simp] theorem squareRoot_sq (u : K) : squareRoot (u ^ 2) = u := by
  exact (squareRoot (K := K)).apply_symm_apply u

@[simp] theorem sq_squareRoot (u : K) : (squareRoot u) ^ 2 = u := by
  exact (squareRoot (K := K)).symm_apply_apply u

private noncomputable def bitOfField (u : K) : Bit := if u = 0 then 0 else 1

private theorem algebraMap_bitOfField {u : K} (hu : u = 0 ∨ u = 1) :
    algebraMap Bit K (bitOfField u) = u := by
  rcases hu with h | h <;> simp [h, bitOfField]

/-- The Frobenius sum reinterpreted as a linear functional into the binary field. -/
noncomputable def bitTrace {d : ℕ} (hK : Fintype.card K = 2 ^ d) : K →ₗ[Bit] Bit :=
  (show K →+ Bit from
    { toFun := fun u => bitOfField (TraceKernel.traceValue d u)
      map_zero' := by
        simp [bitOfField, TraceKernel.traceValue, zero_pow (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))]
      map_add' := by
        intro u v
        apply (algebraMap Bit K).injective
        rw [map_add, algebraMap_bitOfField (TraceKernel.traceValue_bit hK _),
          algebraMap_bitOfField (TraceKernel.traceValue_bit hK _),
          algebraMap_bitOfField (TraceKernel.traceValue_bit hK _), TraceKernel.traceValue_add] }
  ).toZModLinearMap 2

theorem bitTrace_eq_zero {d : ℕ} (hK : Fintype.card K = 2 ^ d) (u : K) :
    bitTrace hK u = 0 ↔ TraceKernel.traceValue d u = 0 := by
  change bitOfField (TraceKernel.traceValue d u) = 0 ↔ _
  by_cases h : TraceKernel.traceValue d u = 0 <;> simp [h, bitOfField]

abbrev Poly (K : Type*) [Field K] (n : ℕ) := ↥(degreeLT K n)

noncomputable def sample (n : ℕ) (v : K) : Poly K n →ₗ[Bit] K :=
  ((leval v).comp (degreeLT K n).subtype).restrictScalars Bit

@[simp] theorem sample_apply (n : ℕ) (v : K) (U : Poly K n) : sample n v U = U.val.eval v := rfl

noncomputable def rootSample (n : ℕ) (v : K) : Poly K n →ₗ[Bit] K :=
  squareRoot.toLinearMap.comp (sample n v)

@[simp] theorem rootSample_apply (n : ℕ) (v : K) (U : Poly K n) :
    rootSample n v U = squareRoot (U.val.eval v) := rfl

theorem rootSample_surj (T : Finset K) {n : ℕ} (hn : T.card ≤ n)
    (u : ↥T → K) : ∃ U : Poly K n, ∀ t : ↥T, rootSample n t.val U = u t := by
  classical
  by_cases ht : T.Nonempty
  · have hpos : 0 < T.card := Finset.card_pos.mpr ht
    let vals := fun t => if h : t ∈ T then (u ⟨t, h⟩) ^ 2 else 0
    obtain ⟨U, hU, hval⟩ := TraceKernel.interpolate T hpos vals
    refine ⟨⟨U, mem_degreeLT.mpr ?_⟩, ?_⟩
    · exact lt_of_le_of_lt (degree_le_natDegree) (WithBot.coe_lt_coe.mpr (hU.trans_le hn))
    · intro t
      rw [rootSample_apply, hval t.val t.property]
      simpa only [vals, dif_pos t.property] using squareRoot_sq (u t)
  · refine ⟨0, ?_⟩
    intro t
    exact (ht ⟨t.val, t.property⟩).elim

private def multiply (a : K) : K →ₗ[Bit] K :=
  (show K →+ K from
    { toFun := fun u => a * u
      map_zero' := mul_zero a
      map_add' := mul_add a }).toZModLinearMap 2

/-- The check on the single symbol at an external address. -/
noncomputable def symbolCheck {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m))
    (T : Finset K) (v : K) : K →ₗ[Bit] Bit :=
  (bitTrace hK).comp (multiply ((TraceKernel.locator T).eval v ^ 2)⁻¹)

theorem symbolCheck_scale_ne_zero (T : Finset K) {v : K} (hv : v ∉ T) :
    ((TraceKernel.locator T).eval v ^ 2)⁻¹ ≠ 0 :=
  inv_ne_zero (pow_ne_zero _ ((TraceKernel.locator_eval_zero T v).not.mpr hv))

noncomputable def check {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m))
    (l : ℕ) (T : Finset K) (v : K) : Poly K (3 * l) →ₗ[Bit] Bit :=
  (symbolCheck hK T v).comp (sample (3 * l) v)

theorem check_eq_zero {m : ℕ} (hK : Fintype.card K = 2 ^ (2 * m))
    (l : ℕ) (T : Finset K) (v : K) (U : Poly K (3 * l)) :
    check hK l T v U = 0 ↔
      TraceKernel.traceValue (2 * m) (U.val.eval v / (TraceKernel.locator T).eval v ^ 2) = 0 := by
  change bitTrace hK (((TraceKernel.locator T).eval v ^ 2)⁻¹ * U.val.eval v) = 0 ↔ _
  rw [bitTrace_eq_zero, div_eq_mul_inv, mul_comm ((TraceKernel.locator T).eval v ^ 2)⁻¹ (U.val.eval v)]

/-- The Artin--Schreier construction sends the small degree space into the ambient space. -/
noncomputable def liftPolynomial {l : ℕ} (T : Finset K) (hT : T.card = 2 * l)
    (Z : Poly K l) : Poly K (3 * l) := by
  refine ⟨TraceKernel.tracePolynomial T Z.val, mem_degreeLT.mpr ?_⟩
  have hZ := mem_degreeLT.mp Z.property
  by_cases h : Z.val = 0
  · simp only [TraceKernel.tracePolynomial, h, zero_pow (by decide : 2 ≠ 0), mul_zero,
      add_zero, degree_zero]
    exact WithBot.bot_lt_coe _
  · rw [degree_eq_natDegree h] at hZ
    change (↑Z.val.natDegree : WithBot ℕ) < (↑l : WithBot ℕ) at hZ
    have hZN : Z.val.natDegree < l := WithBot.coe_lt_coe.mp hZ
    have H : (TraceKernel.tracePolynomial T Z.val).natDegree < 3 * l := by
      unfold TraceKernel.tracePolynomial
      apply (natDegree_add_le _ _).trans_lt
      apply max_lt
      · rw [natDegree_pow]
        omega
      · exact natDegree_mul_le.trans_lt (by rw [TraceKernel.locator_degree, hT]; omega)
    exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr H)

theorem lift_rootSample {l : ℕ} (T : Finset K) (hT : T.card = 2 * l)
    (Z : Poly K l) {v : K} (hv : v ∈ T) :
    rootSample (3 * l) v (liftPolynomial T hT Z) = Z.val.eval v := by
  change squareRoot ((TraceKernel.tracePolynomial T Z.val).eval v) = _
  rw [TraceKernel.tracePolynomial, eval_add, eval_pow, eval_mul, (TraceKernel.locator_eval_zero T v).mpr hv,
    zero_mul, add_zero, squareRoot_sq]

theorem lift_checks {m l : ℕ} (hK : Fintype.card K = 2 ^ (2 * m))
    (T : Finset K) (hT : T.card = 2 * l)
    (Z : Poly K l) {v : K} (hv : v ∉ T) :
    check hK l T v (liftPolynomial T hT Z) = 0 := by
  apply (check_eq_zero hK l T v _).mpr
  change TraceKernel.traceValue (2 * m)
    ((TraceKernel.tracePolynomial T Z.val).eval v / (TraceKernel.locator T).eval v ^ 2) = 0
  have hn : (TraceKernel.locator T).eval v ≠ 0 :=
    (TraceKernel.locator_eval_zero T v).not.mpr hv
  have he : (TraceKernel.tracePolynomial T Z.val).eval v / (TraceKernel.locator T).eval v ^ 2 =
      (Z.val.eval v / (TraceKernel.locator T).eval v) ^ 2 + Z.val.eval v / (TraceKernel.locator T).eval v := by
    simp only [TraceKernel.tracePolynomial, eval_add, eval_pow, eval_mul]
    field_simp [hn]
    ring
  rw [he, TraceKernel.traceValue_artinSchreier hK]

end DG29.TraceControls
