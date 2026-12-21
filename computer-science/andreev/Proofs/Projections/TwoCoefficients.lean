import UniqueReadout
import RelativeSum

namespace Andreev.Two

open Finset Polynomial
variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Geometry

variable (g : Geometry q x r)

noncomputable def z (i : X) := algebraMap F K (g.chart.site i)
noncomputable def vK (a : Batch X) := algebraMap F K (g.v a)
noncomputable def frac (i y : X) (t u : K) := ((t - g.z i) * (u - g.z y))⁻¹
noncomputable def plain (t : K) := -g.front t / nodalSlope g.B t
noncomputable def bent (p : J × Batch X) := -g.front (q.σ (g.t p)) / nodalSlope g.B (g.t p)

theorem front_ne {t : K} (h : t ∈ g.B) : g.front t ≠ 0 := by
  refine prod_ne_zero_iff.mpr fun a ha => sub_ne_zero.mpr ?_
  exact fun e => g.disjoint a ha (e ▸ h)

theorem plain_ne {t : K} (h : t ∈ g.B) : g.plain t ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (g.front_ne h)) (nodalSlope_ne_zero _ _)

theorem bent_ne (p : J × Batch X) : g.bent p ≠ 0 :=
  div_ne_zero (neg_ne_zero.mpr (g.front_ne (g.stable _ (g.back_mem (.inr (p,false))))))
    (nodalSlope_ne_zero _ _)

theorem t_not_base (p : J × Batch X) (u : F) : g.t p ≠ algebraMap F K u := by
  intro h
  exact g.t_not_fixed p (by rw [h,q.σ.commutes])

theorem vK_mem (a : Batch X) : g.vK a ∈ g.B := g.back_mem (.inl a)
theorem t_mem (p : J × Batch X) : g.t p ∈ g.B := g.back_mem (.inr (p,false))

end Geometry

namespace Settings

variable (s : Settings q X J) (g : Geometry q x r)

noncomputable def directTerm (i y : X) (a : Batch X) :=
  g.plain (g.vK a) * algebraMap F K (s.rational a) * g.frac i y (g.vK a) (g.vK a)

noncomputable def localTerm (i y : X) (p : J × Batch X) :=
  q.tr (g.plain (g.t p) * algebraMap F K (s.weight p) * g.frac i y (g.t p) (g.t p))

noncomputable def crossTerm (i y : X) (p : J × Batch X) :=
  q.tr (g.bent p * (q.σ s.β + algebraMap F K (s.weight p)) * (s.d p / q.σ (s.d p)) *
    g.frac i y (g.t p) (q.σ (g.t p)))

noncomputable def entry (i y : X) :=
  (∑ a, s.directTerm g i y a) +
    ∑ p, algebraMap F K (s.localTerm g i y p + s.crossTerm g i y p)

noncomputable def summand (f : Polynomial F) (i : X) (b : Back X J) :=
  -s.values g f b / ((g.back b - g.z i) * nodalSlope g.B (g.back b))

end Settings

#print axioms Geometry.plain_ne
#print axioms Geometry.bent_ne
#print axioms Geometry.t_not_base
#print axioms Geometry.vK_mem
#print axioms Geometry.t_mem
#print axioms Settings.entry
#print axioms Settings.summand

end Andreev.Two
