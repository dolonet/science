import ApplySetting

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

theorem Setting.combine {v : V → F} {f p : K[X]}
    (hf : g.Data (fun i => algebraMap F K (v i)) f) (hp : b.Back (s.packet f) p) :
    s.Fits v (p + C t.β * f) ∧ ∀ i, (p + C t.β * f).eval (a.x i) =
      siteSymbol g b t i (v i, (M *ᵥ v) i) := by
  have eval_sum (z : K) : (p + C t.β * f).eval z = p.eval z + t.β * f.eval z := by
    rw [eval_add, eval_mul, eval_C]
  have at_site (i : V) : (p + C t.β * f).eval (a.x i) =
      siteSymbol g b t i (v i, (M *ᵥ v) i) := by
    rw [eval_sum, s.second hf hp i, hf.2.1 i, siteSymbol, planeMap_apply]
  have p_degree : p ∈ degreeLT K g.A.card := by
    rw [g.size, ← b.size]
    exact hp.1
  have p_fixed := b.back_fixed hp
  refine ⟨⟨?_, fun i => ⟨(M *ᵥ v) i, at_site i⟩, ?_, ?_⟩, at_site⟩
  · rw [← smul_eq_C_mul]
    exact (degreeLT K g.A.card).add_mem p_degree ((degreeLT K g.A.card).smul_mem _ hf.1)
  · intro z hz hsite
    rw [eval_sum, hf.2.2 z hz hsite, mul_zero, add_zero, ← p_fixed, g.fixed z hz]
  · have f_fixed := g.data_fixed hf (fun i => q.σ.commutes (v i))
    exact (b.packet_pair t s.l s.fixed f_fixed p_fixed hp.1 eval_sum).mpr hp

#print axioms Andreev.Subfield.Setting.combine

end Andreev.Subfield
