import CubicSides
import PowerDescent
import Mathlib.LinearAlgebra.Projection

namespace Andreev.Trace

open FiniteDimensional

/-- Linear coordinates on the image of the Artin–Schreier map give a
surjective reading map whenever fewer than `h` coordinates are required. -/
theorem read_map {K : Type} [Field K] [Fintype K] {p h u : ℕ}
    [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K]
    (hq : Fintype.card K = p ^ h) (hu : u < h) :
    ∃ η ℓ : K →ₗ[ZMod p] (Fin u → ZMod p),
      Function.Surjective ℓ ∧ ∀ z, η (z ^ p - z) = ℓ z := by
  classical
  let F := ZMod p
  let ι := algebraMap F K
  let frob : K →ₐ[F] K :=
    { _root_.frobenius K p with
      commutes' := fun a => by
        change (ι a) ^ p = ι a
        rw [← map_pow, ZMod.pow_card] }
  let α : K →ₗ[F] K := frob.toLinearMap - LinearMap.id
  have hα (z : K) : α z = z ^ p - z := rfl
  have hker : LinearMap.ker α = LinearMap.range (Algebra.linearMap F K) := by
    ext z
    constructor
    · intro hz
      have hz' : z ^ p = z := by
        simpa only [LinearMap.mem_ker, hα, sub_eq_zero] using hz
      exact Andreev.PowerDescent.exists_preimage_of_pow_card_eq ι
        (by rwa [ZMod.card])
    · rintro ⟨a, rfl⟩
      change α (ι a) = 0
      rw [hα, ← map_pow, ZMod.pow_card, sub_self]
  have hkerRank : finrank F (LinearMap.ker α) = 1 := by
    rw [hker, LinearMap.finrank_range_of_inj ι.injective, finrank_self]
  have hdim : finrank F K = h := by
    have hc := card_eq_pow_finrank (K := F) (V := K)
    change Fintype.card K = Fintype.card (ZMod p) ^ finrank F K at hc
    rw [ZMod.card, hq] at hc
    exact Nat.pow_right_injective (Fact.out : p.Prime).two_le hc.symm
  let image := LinearMap.range α
  have hu' : u ≤ finrank F image := by
    change u ≤ finrank F (LinearMap.range α)
    have hrank := α.finrank_range_add_finrank_ker
    rw [hkerRank, hdim] at hrank
    omega
  let coords := (finBasis F image).equivFun
  let read : image →ₗ[F] (Fin u → F) :=
    (LinearMap.funLeft F F (Fin.castLE hu')).comp coords.toLinearMap
  have hread : Function.Surjective read :=
    (LinearMap.funLeft_surjective_of_injective F F _ (Fin.castLE_injective hu')).comp
      coords.surjective
  obtain ⟨other, hother⟩ := image.exists_isCompl
  let project := image.linearProjOfIsCompl other hother
  let toImage := LinearMap.rangeRestrict α
  let η := read.comp project
  let ℓ := read.comp toImage
  refine ⟨η, ℓ, hread.comp α.surjective_rangeRestrict, fun z => ?_⟩
  rw [← hα]
  change read (project (toImage z)) = read (toImage z)
  exact congrArg read (Submodule.linearProjOfIsCompl_apply_left hother (toImage z))

#print axioms read_map

end Andreev.Trace
