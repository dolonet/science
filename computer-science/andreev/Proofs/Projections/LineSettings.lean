import FirstValues
import BackValues
import ConjugateNodes
import SplitQuadratic
import LineReadout

namespace Andreev.Two

open Polynomial

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

structure Settings (q : SquareField F K) (X J : Type) [Fintype X] where
  β : K
  moved : q.σ β ≠ β
  d : J × Batch X → K
  nz : ∀ i, d i ≠ 0
  weight : J × Batch X → F
  rational : Batch X → F

namespace Settings

variable (s : Settings q X J)

noncomputable def direction : Back X J → K
  | .inl i => β s + algebraMap F K (s.rational i)
  | .inr (p,false) => s.d p
  | .inr (p,true) => q.σ (s.d p * (q.σ s.β + algebraMap F K (s.weight p)))

noncomputable def orbit (p : J × Batch X) (v : K) : K :=
  algebraMap F K (s.weight p) * v + (q.σ s.β + algebraMap F K (s.weight p)) *
    (s.d p / q.σ (s.d p)) * q.σ v

noncomputable def values (g : Geometry q x r) (f : Polynomial F) : Back X J → K
  | .inl i => algebraMap F K (s.rational i * f.eval (g.v i))
  | .inr (p,false) => s.orbit p ((f.map (algebraMap F K)).eval (g.t p))
  | .inr (p,true) => q.σ (s.orbit p ((f.map (algebraMap F K)).eval (g.t p)))

theorem direction_ne (b : Back X J) : s.direction b ≠ 0 := by
  rcases b with i|⟨p,_|_⟩
  · intro h
    change s.β + algebraMap F K (s.rational i) = 0 at h
    exact q.shift_ne_zero s.moved (s.rational i)
      (by simpa only [map_add,q.σ.commutes,map_zero] using congrArg q.σ h)
  · exact s.nz p
  · exact (map_ne_zero q.σ).mpr (mul_ne_zero (s.nz p) (q.shift_ne_zero s.moved _))

theorem unique_return (g : Geometry q x r) (f : Polynomial F) :
    ∃! p, g.BackFit (s.values g f) p :=
  g.back_unique _ (fun _ => q.σ.commutes _) (fun _ => rfl)

end Settings

#print axioms Settings.direction_ne
#print axioms Settings.unique_return

end Andreev.Two
