import CrossChoice
import GreedyFunctional

namespace Andreev.Two

open Finset Polynomial DG29.TransferBasis

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K] [DecidableEq X]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

noncomputable def Geometry.pairDirection (g : Geometry q x r) (α : K) (j : J) : Batch X → K :=
  q.directions α (fun a => g.t (j,a))
    (fun a => ((g.chart.denominator j).map (algebraMap F K)).eval (g.t (j,a)))
    (fun a => g.bent (j,a))

theorem Geometry.pairDirection_ne (g : Geometry q x r) {α : K} (ha : α ≠ 0)
    (j : J) (a : Batch X) : g.pairDirection α j a ≠ 0 :=
  q.dir_ne ha _ _ _ a

theorem Geometry.fixed_cross (g : Geometry q x r) {α : K} (hm : q.σ α ≠ α)
    (ht : α + q.σ α ≠ 0) (β : K) (w : X → J → F) (j : J) :
    ∃ v : Batch X → F, ∀ i y : X,
      (∑ a : Batch X, q.tr (g.bent (j,a) * (q.σ β + algebraMap F K (v a)) *
        (g.pairDirection α j a / q.σ (g.pairDirection α j a)) *
        g.frac i y (g.t (j,a)) (q.σ (g.t (j,a))))) =
          if (r j).act (x i) = x y then w i j else 0 := by
  let t : Batch X ↪ K := ⟨fun a => g.t (j,a), fun a a' h => by
    have hb : g.back (.inr ((j,a),false)) = g.back (.inr ((j,a'),false)) := h
    simpa using g.back.injective hb⟩
  let Q := (g.chart.denominator j).map (algebraMap F K)
  have hQ (a : Batch X) : Q.eval (t a) ≠ 0 :=
    g.chart.denominator_ne j (g.t_not_base (j,a))
  obtain ⟨L, hL⟩ := g.chart.pole_functional j (fun i => w i j)
  obtain ⟨v, hv⟩ := q.greedy_functional hm ht Q t hQ
    (fun a => g.bent (j,a)) (fun a => g.bent_ne (j,a)) β
    (L.comp (degreeLT F (2 * Fintype.card X)).subtype)
  refine ⟨v, fun i y => ?_⟩
  let U : degreeLT F (2 * Fintype.card X) := ⟨_, g.chart.numerator_lt j i y⟩
  have value (a : Batch X) : fractionEvaluation Q (t a) U =
      g.frac i y (g.t (j,a)) (q.σ (g.t (j,a))) := by
    rw [fractionEvaluation_apply]
    exact g.chart.pole_value j i y (g.t_not_base (j,a))
      (Finset.mem_filter.mp (g.chosen (j,a))).2.1
  calc
    _ = L (g.chart.numerator j i y) := by simpa only [value] using hv U
    _ = _ := hL i y

#print axioms Andreev.Two.Geometry.pairDirection
#print axioms Andreev.Two.Geometry.pairDirection_ne
#print axioms Andreev.Two.Geometry.fixed_cross

end Andreev.Two
