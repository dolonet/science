import TwoCoordinatesBasis
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Two

open Polynomial

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

theorem SquareField.conj_eval (q : SquareField F K) (f : Polynomial F) (z : K) :
    (f.map (algebraMap F K)).eval (q.σ z) = q.σ ((f.map (algebraMap F K)).eval z) := by
  have fixedMap : q.σ.toAlgHom.toRingHom.comp (algebraMap F K) = algebraMap F K :=
    RingHom.ext q.σ.commutes
  simpa only [eval_map, fixedMap] using
    (hom_eval₂ (p := f) (algebraMap F K) q.σ.toAlgHom.toRingHom z).symm

theorem SquareField.descend (q : SquareField F K) (S : Finset K)
    (hS : ∀ t ∈ S, q.σ t ∈ S) (p : Polynomial K) (hp : p ∈ degreeLT K S.card)
    (h : ∀ t ∈ S, p.eval (q.σ t) = q.σ (p.eval t)) :
    ∃ f : Polynomial F, f ∈ degreeLT F S.card ∧ f.map (algebraMap F K) = p := by
  rw [mem_degreeLT] at hp
  have invariant : p.map q.σ.toAlgHom.toRingHom = p := by
    have hdegree : (p.map q.σ.toAlgHom.toRingHom).degree < S.card :=
      (degree_map_le _ p).trans_lt hp
    refine eq_of_degrees_lt_of_eval_finset_eq S hdegree hp ?_
    intro t ht
    have hc := hom_eval₂ (p := p) (RingHom.id K) q.σ.toAlgHom.toRingHom (q.σ t)
    rw [eval₂_eq_eval_map, eval₂_eq_eval_map, map_id, RingHom.comp_id] at hc
    change q.σ (p.eval (q.σ t)) =
      (p.map q.σ.toAlgHom.toRingHom).eval (q.σ (q.σ t)) at hc
    rw [q.invol] at hc
    rw [← hc, ← h (q.σ t) (hS t ht), q.invol]
  have range : p ∈ (mapRingHom (algebraMap F K)).range := by
    rw [mem_map_range]
    intro n
    apply q.fixed.mp
    simpa only [coeff_map] using congrArg (fun r : Polynomial K => r.coeff n) invariant
  obtain ⟨f, hf⟩ := range
  change f.map (algebraMap F K) = p at hf
  refine ⟨f, mem_degreeLT.mpr ?_, hf⟩
  rwa [← degree_map f (algebraMap F K), hf]

#print axioms SquareField.conj_eval
#print axioms SquareField.descend

end Andreev.Two
