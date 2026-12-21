import TwoCoefficients
import PoleDegree
import PoleValues
import SelectPoles
import ChoiceTrace

namespace Andreev.Two

open Finset Polynomial DG29.TransferBasis

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K] [DecidableEq X]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

theorem Geometry.cross_choice (g : Geometry q x r) {β : K} (hβ : q.σ β ≠ β) (w : X → J → F) :
    ∃ d : J × Batch X → K, (∀ p, d p ≠ 0) ∧ ∃ v : J × Batch X → F, ∀ (i y : X) (j : J),
      (∑ a : Batch X, q.tr (g.bent (j,a) * (q.σ β + algebraMap F K (v (j,a))) *
        (d (j,a) / q.σ (d (j,a))) * g.frac i y (g.t (j,a)) (q.σ (g.t (j,a))))) =
          if (r j).act (x i) = x y then w i j else 0 := by
  have realize (j : J) :
      ∃ (d : Batch X → K) (v : Batch X → F), (∀ a, d a ≠ 0) ∧ ∀ i y : X,
        (∑ a : Batch X, q.tr (g.bent (j,a) * (q.σ β + algebraMap F K (v a)) *
          (d a / q.σ (d a)) * g.frac i y (g.t (j,a)) (q.σ (g.t (j,a))))) =
            if (r j).act (x i) = x y then w i j else 0 := by
    let t : Batch X ↪ K := ⟨fun a => g.t (j,a), fun a a' h => by
      have hb : g.back (.inr ((j,a),false)) = g.back (.inr ((j,a'),false)) := h
      simpa using g.back.injective hb⟩
    let Q := (g.chart.denominator j).map (algebraMap F K)
    have hQ (a : Batch X) : Q.eval (t a) ≠ 0 :=
      g.chart.denominator_ne j (g.t_not_base (j,a))
    obtain ⟨d, hd, _, hrealize⟩ := q.realize_trace hβ Q t hQ
      (fun a => g.bent (j,a)) (fun a => g.bent_ne (j,a))
    obtain ⟨L, hL⟩ := g.chart.pole_functional j (fun i => w i j)
    obtain ⟨v, hv⟩ := hrealize (L.comp (degreeLT F (2 * Fintype.card X)).subtype)
    refine ⟨d, v, hd, fun i y => ?_⟩
    let U : degreeLT F (2 * Fintype.card X) := ⟨_, g.chart.numerator_lt j i y⟩
    have value (a : Batch X) : fractionEvaluation Q (t a) U =
        g.frac i y (g.t (j,a)) (q.σ (g.t (j,a))) := by
      rw [fractionEvaluation_apply]
      exact g.chart.pole_value j i y (g.t_not_base (j,a))
        (Finset.mem_filter.mp (g.chosen (j,a))).2.1
    calc
      _ = L (g.chart.numerator j i y) := by simpa only [value] using hv U
      _ = _ := hL i y
  choose d v hd hv using realize
  exact ⟨fun p => d p.1 p.2, fun p => hd p.1 p.2, fun p => v p.1 p.2, fun i y j => hv j i y⟩

#print axioms Andreev.Two.Geometry.cross_choice

end Andreev.Two
