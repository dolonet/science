import OrbitContribution

namespace Andreev.Subfield

open Function Finset Andreev.Two

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  (b : OrbitBasis a) (g : Front a) [DecidableEq K]

noncomputable def OrbitBasis.entry (t : Tune q) (j : V × V) (l : K) (ij : V × V) : K :=
  b.share ij.1 j (t.read l (g.weight (b.t j) ij.2))

noncomputable def OrbitBasis.effect (t : Tune q) (j ij : V × V) : K :=
  b.entry g t j 1 ij - b.entry g t j 0 ij

theorem OrbitBasis.entry_fixed (t : Tune q) (j : V × V) (l : K) (ij : V × V) :
    q.σ (b.entry g t j l ij) = b.entry g t j l ij :=
  b.share_fixed _ _ _

theorem OrbitBasis.effect_fixed (t : Tune q) (j ij : V × V) :
    q.σ (b.effect g t j ij) = b.effect g t j ij := by
  rw [OrbitBasis.effect, map_sub, b.entry_fixed, b.entry_fixed]

theorem OrbitBasis.effect_eq (t : Tune q) (j ij : V × V) :
    b.effect g t j ij = q.response (b.backWeight ij.1 j)
      (t.delta^2 * g.weight (b.t j) ij.2) t.u := by
  rw [OrbitBasis.effect, OrbitBasis.entry, OrbitBasis.entry, b.share_read t (map_one q.σ),
    one_mul, add_sub_cancel_left]

theorem OrbitBasis.affine (t : Tune q) (j : V × V) {l : K} (hl : q.σ l = l) (ij : V × V) :
    b.entry g t j l ij = b.entry g t j 0 ij + l * b.effect g t j ij := by
  rw [b.effect_eq]
  exact b.share_read t hl _ _ _

theorem OrbitBasis.usable {β γ : K} (hb : q.σ β ≠ β) (hg : q.tr γ = 1) :
    ∃ t : Tune q, t.β = β ∧ t.γ = γ ∧ LinearIndependent K (b.effect g t) := by
  let d (p : (V × V) × Fin r) := nodalSlope b.B (b.node p)
  let p (j : V × V) := (β - q.σ β)^2 * nodalValue g.A (b.t j)
  have nonzero (j : V × V) : p j ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (sub_ne_zero.mpr hb.symm)) (nodalValue_ne_zero (b.t_out g j))
  obtain ⟨u,hu,rank⟩ := b.pick d p (fun _ => nodalSlope_ne_zero _ _) nonzero
  let t : Tune q := ⟨β,γ,u,hb,hg,hu⟩
  refine ⟨t,rfl,rfl,?_⟩
  have he : b.effect g t = b.slope d p u := by
    funext j ij
    rw [b.effect_eq, Front.weight, ← mul_div_assoc]
    rfl
  rwa [he]

#print axioms OrbitBasis.entry_fixed
#print axioms OrbitBasis.effect_fixed
#print axioms OrbitBasis.effect_eq
#print axioms OrbitBasis.affine
#print axioms OrbitBasis.usable

end Andreev.Subfield
