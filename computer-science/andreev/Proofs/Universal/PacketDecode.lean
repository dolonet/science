import ApplySetting

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

theorem Setting.decode {v : V → F} {Z f : K[X]} (pass : s.Fits v Z)
    (hf : g.Data (fun i => algebraMap F K (v i)) f) :
    b.Back (s.packet f) (Z - C t.β * f) := by
  let p := Z - C t.β * f
  have deg : p ∈ degreeLT K g.A.card := by
    change Z - C t.β * f ∈ degreeLT K g.A.card
    rw [← smul_eq_C_mul]
    exact (degreeLT K g.A.card).sub_mem pass.1 ((degreeLT K g.A.card).smul_mem t.β hf.1)
  have eval (z : K) : p.eval z = Z.eval z - t.β * f.eval z := by
    simp only [p, eval_sub, eval_mul, eval_C]
  have hp : ∀ z, p.eval (q.σ z) = q.σ (p.eval z) := by
    apply q.fixed_interp deg
    intro z hz
    rw [g.fixed z hz]
    by_cases hs : ∃ i, a.x i = z
    · obtain ⟨i, rfl⟩ := hs
      obtain ⟨c, hc⟩ := pass.2.1 i
      have value : p.eval (a.x i) = nodalValue b.B (a.x i) * algebraMap F K c := by
        rw [eval, hc, hf.2.1 i, siteSymbol, planeMap_apply, add_sub_cancel_right]
      rw [value, _root_.map_mul, b.scale_fixed i, q.σ.commutes]
    · have off (i : V) : a.x i ≠ z := fun hi => hs ⟨i, hi⟩
      rw [eval, hf.2.2 z hz off, mul_zero, sub_zero, pass.2.2.1 z hz off]
  have eq (z : K) : Z.eval z = p.eval z + t.β * f.eval z := by
    rw [eval, sub_add_cancel]
  have degB : p ∈ degreeLT K b.B.card := by
    rwa [b.size, ← g.size]
  exact (b.packet_pair t s.l s.fixed
    (g.data_fixed hf (fun i => q.σ.commutes (v i))) hp degB eq).mp pass.2.2.2

#print axioms Andreev.Subfield.Setting.decode

end Andreev.Subfield
