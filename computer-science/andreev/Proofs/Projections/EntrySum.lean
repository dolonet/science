import RationalEntry
import PairEntry

namespace Andreev.Two

open Finset Polynomial
variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Settings

variable (s : Settings q X J) (g : Geometry q x r)

theorem entry_sum {a : X → F} {f p : Polynomial F}
    (hf : g.FirstFit a f) (hp : g.BackFit (s.values g f) p) (i : X) :
    algebraMap F K (p.eval (g.chart.site i) / g.scale i) =
      ∑ y, s.entry g i y * algebraMap F K (a y) := by
  rw [map_div₀,g.scale_eq,g.back_eval hp]
  change ∑ b, s.summand g f i b = _
  rw [Fintype.sum_sum_type,Fintype.sum_prod_type]
  have pair (v : J × Batch X) :
      ∑ b, s.summand g f i (.inr (v,b)) =
        ∑ y, algebraMap F K (s.localTerm g i y v + s.crossTerm g i y v) * algebraMap F K (a y) := by
    rw [Fintype.sum_bool,add_comm]
    exact s.pair_entry g hf i v
  simp only [s.direct_entry g hf,pair,entry,add_mul,sum_mul,sum_add_distrib]
  exact congrArg₂ (· + ·) sum_comm sum_comm

theorem implements_of_entries {M : (X → F) →ₗ[F] (X → F)}
    {A : X → X → F} (h : ∀ i y, s.entry g i y = algebraMap F K (A i y))
    (mul : ∀ a i, M a i = ∑ y, A i y * a y) :
    s.Implements g M := by
  intro a f p hf hp i
  apply (algebraMap F K).injective
  simp only [s.entry_sum g hf hp,mul,map_sum,map_mul,h]

end Settings

#print axioms Settings.entry_sum
#print axioms Settings.implements_of_entries

end Andreev.Two
