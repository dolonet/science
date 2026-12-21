import GraphTable
import BuildSquare
import ReadMap
import MatrixTime
import MappedEval

namespace Andreev.Bit

open scoped BigOperators

/-- Two coordinate dot products and their pullback by the Artin–Schreier map. -/
theorem form_pair_linear {K : Type} [Field K] {p h : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (e : K ≃ₗ[ZMod p] (Fin h → ZMod p)) (a : K × K) :
    ∃ η ℓ : K →ₗ[ZMod p] (Fin 2 → ZMod p),
      (∀ z, η (z ^ p - z) = ℓ z) ∧
        ∀ z j, η z j = ∑ t, e (if j = 0 then a.1 else a.2) t * e z t := by
  let c (j : Fin 2) := e (if j = 0 then a.1 else a.2)
  let η : K →ₗ[ZMod p] (Fin 2 → ZMod p) :=
    { toFun := fun z j => ∑ t, c j t * e z t
      map_add' := by
        intro x y
        funext j
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro r x
        funext j
        simp [Finset.mul_sum, mul_left_comm] }
  let frob : K →ₐ[ZMod p] K :=
    { _root_.frobenius K p with
      commutes' := fun r => by
        change (algebraMap (ZMod p) K r) ^ p = algebraMap (ZMod p) K r
        rw [← map_pow, ZMod.pow_card] }
  refine ⟨η, η.comp (frob.toLinearMap - LinearMap.id), ?_, fun _ _ => rfl⟩
  intro z
  rw [LinearMap.comp_apply, LinearMap.sub_apply]
  rfl

/-- Choose coordinate dot products whose Artin–Schreier pullback is surjective. -/
theorem exists_form_pair {K : Type} [Field K] [Fintype K] {p h : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (e : K ≃ₗ[ZMod p] (Fin h → ZMod p)) (hq : Fintype.card K = p ^ h) (hh : 2 < h) :
    ∃ (a : K × K) (η ℓ : K →ₗ[ZMod p] (Fin 2 → ZMod p)),
      Function.Surjective ℓ ∧ (∀ z, η (z ^ p - z) = ℓ z) ∧
        ∀ z j, η z j = ∑ t, e (if j = 0 then a.1 else a.2) t * e z t := by
  classical
  obtain ⟨η, ℓ, hsurj, heq⟩ := Andreev.Trace.read_map hq hh
  let basisVector (t : Fin h) : K := e.symm (Pi.single t 1)
  let c (j : Fin 2) (t : Fin h) := η (basisVector t) j
  let a := (e.symm (c 0), e.symm (c 1))
  refine ⟨a, η, ℓ, hsurj, heq, fun z j => ?_⟩
  have hexpand : (∑ t, e z t • basisVector t) = z := by
    apply e.injective
    simp only [map_sum, map_smul, basisVector, LinearEquiv.apply_symm_apply]
    funext k
    simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq', mul_ite]
  have hc : e (if j = 0 then a.1 else a.2) = c j := by
    fin_cases j <;> simp [a]
  rw [hc]
  calc
    η z j = η (∑ t, e z t • basisVector t) j := by rw [hexpand]
    _ = ∑ t, c j t * e z t := by
      simp [c, Finset.sum_apply, mul_comm]

#print axioms form_pair_linear
#print axioms exists_form_pair

end Andreev.Bit
