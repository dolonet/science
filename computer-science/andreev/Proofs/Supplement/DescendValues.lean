import PowerDescent
import Mathlib.LinearAlgebra.Lagrange

namespace Andreev.Raise

open Polynomial

theorem descend {F K : Type} [Field F] [Field K] [Fintype F] (e : F →+* K)
    {k : ℕ} (hk : k < Fintype.card F) (P : K[X]) (hd : P.natDegree ≤ k)
    (vals : ∀ x : F, ∃ y : F, e y = P.eval (e x)) :
    ∃ f : F[X], f.natDegree ≤ k ∧ f.map e = P := by
  classical
  obtain ⟨σ, _, hcomp, hdesc⟩ := Andreev.PowerDescent.exists_cardFrobenius e
  have hfix (x : F) : σ (e x) = e x := DFunLike.congr_fun hcomp x
  let base : Finset K := Finset.univ.map ⟨e, e.injective⟩
  have hcard : P.natDegree < base.card := by
    simpa [base] using hd.trans_lt hk
  have hdegree : P.degree < base.card :=
    degree_le_natDegree.trans_lt (by exact_mod_cast hcard)
  have hinvariant : P.map σ = P := by
    refine eq_of_degrees_lt_of_eval_finset_eq base
      ((degree_map_le σ P).trans_lt hdegree) hdegree ?_
    intro z hz
    obtain ⟨x, _, rfl⟩ := Finset.mem_map.mp hz
    change (P.map σ).eval (e x) = P.eval (e x)
    obtain ⟨y, hy⟩ := vals x
    have heval := hom_eval₂ (p := P) (RingHom.id K) σ (e x)
    rw [eval₂_eq_eval_map, eval₂_eq_eval_map, map_id, RingHom.comp_id, hfix] at heval
    rw [← heval, ← hy, hfix]
  have hrange : P ∈ (mapRingHom e).range := by
    rw [mem_map_range]
    intro n
    apply hdesc
    simpa only [coeff_map] using congrArg (fun p : K[X] => p.coeff n) hinvariant
  obtain ⟨f, hf⟩ := hrange
  change f.map e = P at hf
  refine ⟨f, ?_, hf⟩
  rwa [← natDegree_map e, hf]

#print axioms Andreev.Raise.descend

end Andreev.Raise
