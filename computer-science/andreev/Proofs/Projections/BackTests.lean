import LineSettings

namespace Andreev.Two

open Polynomial

variable {F K X J : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype X] [Fintype J] [DecidableEq F] [DecidableEq K]
  {q : SquareField F K} {x : X ↪ Option F} {r : J → Reflection F}

namespace Settings

variable (s : Settings q X J) (g : Geometry q x r) (f p : Polynomial F)

private theorem rational_test (i : Batch X) :
    onLine F (s.direction (.inl i))
      ((p.map (algebraMap F K) + C s.β * f.map (algebraMap F K)).eval (g.back (.inl i))) ↔
      (p.map (algebraMap F K)).eval (g.back (.inl i)) = s.values g f (.inl i) := by
  change onLine F (s.β + algebraMap F K (s.rational i))
    ((p.map (algebraMap F K) + C s.β * f.map (algebraMap F K)).eval
      (algebraMap F K (g.v i))) ↔
    (p.map (algebraMap F K)).eval (algebraMap F K (g.v i)) =
      algebraMap F K (s.rational i * f.eval (g.v i))
  simp only [eval_add, eval_mul, eval_C, eval_map, eval₂_hom]
  constructor
  · rintro ⟨a, ha⟩
    rw [add_mul, ← map_mul, add_comm (s.β * algebraMap F K a)] at ha
    have hc := congrArg (q.coords s.moved) ha
    rw [q.coordinates, q.coordinates] at hc
    have ha' : f.eval (g.v i) = a := congrArg Prod.fst hc
    have he : p.eval (g.v i) = s.rational i * a := congrArg Prod.snd hc
    rw [← ha'] at he
    exact congrArg (algebraMap F K) he
  · intro h
    refine ⟨f.eval (g.v i), ?_⟩
    rw [h, map_mul, add_mul, add_comm]

private theorem pair_test (i : J × Batch X) :
    let Z := p.map (algebraMap F K) + C s.β * f.map (algebraMap F K)
    (onLine F (s.direction (.inr (i, false))) (Z.eval (g.back (.inr (i, false)))) ∧
      onLine F (s.direction (.inr (i, true))) (Z.eval (g.back (.inr (i, true))))) ↔
    (p.map (algebraMap F K)).eval (g.back (.inr (i, false))) = s.values g f (.inr (i, false)) := by
  dsimp only
  change
    onLine F (s.d i) (_ : K) ∧
      onLine F (q.σ (s.d i * (q.σ s.β + algebraMap F K (s.weight i))))
        ((p.map (algebraMap F K) + C s.β * f.map (algebraMap F K)).eval (q.σ (g.t i))) ↔ _
  rw [q.line_conj]
  simp only [eval_add, eval_mul, eval_C, map_add, map_mul, q.conj_eval, q.invol]
  exact q.pair_iff s.moved (s.nz i) (s.weight i) _ _

theorem back_tests (hp : p ∈ degreeLT F g.A.card) :
    (∀ i : Back X J, onLine F (s.direction i)
      ((p.map (algebraMap F K) + C s.β * f.map (algebraMap F K)).eval (g.back i))) ↔
      g.BackFit (s.values g f) p := by
  constructor
  · intro h
    refine ⟨hp, ?_⟩
    rintro (i | ⟨i, b⟩)
    · exact (s.rational_test g f p i).mp (h _)
    · have he := (s.pair_test g f p i).mp ⟨h _, h _⟩
      cases b
      · exact he
      · change (p.map (algebraMap F K)).eval (q.σ (g.t i)) =
          q.σ (s.values g f (.inr (i, false)))
        rw [q.conj_eval, ← he]
        rfl
  · rintro ⟨_, h⟩ (i | ⟨i, b⟩)
    · exact (s.rational_test g f p i).mpr (h _)
    · have ht := (s.pair_test g f p i).mpr (h _)
      cases b
      · exact ht.1
      · exact ht.2

end Settings

#print axioms Andreev.Two.Settings.back_tests

end Andreev.Two
