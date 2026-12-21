import CubicSides

namespace Andreev.Trace

open Polynomial

def pullLabels (F Y : Type) [Field F] [AddCommGroup Y] [Module F Y] {T I : Type}
    (i : T → I) : (I → Y) →ₗ[F] (T → Y) where
  toFun f j := f (i j)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def labels (F Y : Type) [Field F] [AddCommGroup Y] [Module F Y] {T I J : Type}
    (l : T → I) (r : T → J) : Submodule F (T → Y) :=
  LinearMap.range (pullLabels F Y l) ⊔ LinearMap.range (pullLabels F Y r)

structure Fraction {K T F Y : Type} [Field K] [Field F] [Algebra F K]
    [AddCommGroup Y] [Module F Y] (x : T → K) (ℓ : K →ₗ[F] Y) (U : Submodule F (T → Y)) where
  q : K[X]
  w : K[X]
  monic : q.Monic
  irred : Irreducible q
  degree : q.natDegree = 3
  num : w ≠ 0 ∧ w.natDegree < 3
  regular : ∀ t, q.eval (x t) ≠ 0
  mem : (fun t => ℓ (w.eval (x t) / q.eval (x t))) ∈ U

noncomputable def Fraction.col {K T F Y : Type} [Field K] [Field F] [Algebra F K]
    [AddCommGroup Y] [Module F Y] {x : T → K} {ℓ : K →ₗ[F] Y} {U : Submodule F (T → Y)}
    (z : Fraction x ℓ U) (t : T) : Y := ℓ (z.w.eval (x t) / z.q.eval (x t))

end Andreev.Trace
