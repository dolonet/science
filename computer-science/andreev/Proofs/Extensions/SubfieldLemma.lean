import PacketPlain
import PacketResult

namespace Andreev.Subfield

open Function Finset Polynomial Andreev.Two Matrix

variable {F K V : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  [Fintype V] {r : ℕ} {q : Extension F K r} {a : Sites q V}
  {b : OrbitBasis a} {g : Front a} [DecidableEq K] {t : Tune q}
  {M : Matrix V V F} (s : Setting b g t M)

/-- The bijection uses the polynomial degree bound in Accepted. -/
def Setting.Correct : Prop :=
  g.A.card = r * Fintype.card V ^ 2 ∧
  (b.rows g).card = g.A.card + 2 * Fintype.card V ^ 2 ∧
  (∀ j, a.x j ∈ b.rows g) ∧
  (∃ W : Submodule F K, FiniteDimensional.finrank F W = 2 ∧
    ∀ j, Injective (siteSymbol g b t j) ∧ LinearMap.range (siteSymbol g b t j) = W) ∧
  (∀ d j, (s.readings d).val.val.eval (a.x j) = siteSymbol g b t j (d j,(M *ᵥ d) j)) ∧
  (∀ (Z : s.Accepted) j, Z.val.val.eval (a.x j) =
    siteSymbol g b t j (s.readings.symm Z j,(M *ᵥ s.readings.symm Z) j)) ∧
  (r = 2 → ∀ z ∈ b.rows g, (∀ j, a.x j ≠ z) →
    ∃ L : K →ₗ[F] F, L ≠ 0 ∧ ∀ y, y ∈ s.allowed z ↔ L y = 0)

theorem Setting.correct : s.Correct := by
  obtain ⟨W,dim,eq⟩ := same_plane g b t
  exact ⟨g.size, by rw [g.size,b.rows_card], fun j => b.front_mem g (g.cover j),
    ⟨W,dim,fun j => ⟨site_inj g b t j,eq j⟩⟩,
    s.poly_site, s.readings_site, fun hr _ hz off => s.auxiliary _ hr hz off⟩

/-- The rows, orbits, and coordinate plane can be fixed for every matrix. -/
theorem arbitrary_second (hr : 2 ≤ r) (card : Fintype.card K = Fintype.card F ^ r)
    (x : V ↪ F) (hn : 1 ≤ Fintype.card V) (size : r * Fintype.card V ^ 2 ≤ Fintype.card F) :
    ∃ (q : Extension F K r) (a : Sites q V) (b : OrbitBasis a) (g : Front a) (t : Tune q),
      a.x = (algebraMap F K) ∘ x ∧
      ∀ M : Matrix V V F, ∃ s : Setting b g t M, s.Correct := by
  obtain ⟨q,a,eq⟩ := Sites.exists_of_embedding hr card x hn size
  obtain ⟨b,g,t,all⟩ := a.prepare
  refine ⟨q,a,b,g,t,eq,fun M => ?_⟩
  obtain ⟨s⟩ := all M
  exact ⟨s,s.correct⟩

#print axioms Setting.Correct
#print axioms Setting.correct
#print axioms arbitrary_second

end Andreev.Subfield
