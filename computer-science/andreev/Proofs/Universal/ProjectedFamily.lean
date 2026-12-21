import GeneratorImages

namespace Andreev.Two

open Andreev.Bit Matrix

variable {K V Q C R H : Type} [Field K] [AddCommGroup V] [Module K V]
  [AddCommGroup Q] [Module K Q] [Fintype C] [Fintype R]
  (e : Numbering R) (f : Numbering C)
  (v : C → V) (hv : Submodule.span K (Set.range v) = ⊤)
  (p : V →ₗ[K] Q) (b : Q →ₗ[K] (R → K)) (hb : Function.Injective b)

/-- Clear constraints by a linear section on their image. The generating
family can contain both repetitions and zeros. -/
noncomputable def clearConstraints : V →ₗ[K] ↥(LinearMap.ker p) :=
  let a := b.comp p
  let L := pivotMatrix e f (generatorMatrix v a)
  let c := LinearMap.id - (synthesize K v).comp (L.mulVecLin.comp a)
  LinearMap.codRestrict _ c (by
    intro w
    rw [LinearMap.mem_ker]
    apply hb
    change a (w - synthesize K v (L *ᵥ a w)) = b 0
    rw [map_zero, map_sub, solve_on_generators e f v hv a, sub_self])

theorem clearConstraints_span :
    Submodule.span K (Set.range (clearConstraints e f v hv p b hb ∘ v)) = ⊤ := by
  rw [Set.range_comp, ← Submodule.map_span, hv, Submodule.map_top, LinearMap.range_eq_top]
  intro w
  refine ⟨w.val,Subtype.ext ?_⟩
  let L := pivotMatrix e f (generatorMatrix v (b.comp p))
  change w.val - synthesize K v (L *ᵥ b (p w.val)) = w.val
  rw [LinearMap.mem_ker.mp w.property, map_zero, mulVec_zero, map_zero, sub_zero]

theorem clearConstraints_table (g : V →ₗ[K] (H → K)) (r : H) (c : C) :
    g (clearConstraints e f v hv p b hb (v c)).val r =
      g (v c) r - (generatorMatrix v g *ᵥ
        (pivotMatrix e f (generatorMatrix v (b.comp p)) *ᵥ b (p (v c)))) r := by
  let L := pivotMatrix e f (generatorMatrix v (b.comp p))
  change g (v c - synthesize K v (L *ᵥ b (p (v c)))) r = _
  rw [map_sub, on_generators, Pi.sub_apply]

#print axioms clearConstraints_span
#print axioms clearConstraints_table

end Andreev.Two
