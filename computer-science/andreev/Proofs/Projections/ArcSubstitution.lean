import VerifierSum
import ChainFactors
import HCChain

namespace Andreev.Cuts

open Andreev.Network DG29.NW DG285.HCProjection
open scoped BigOperators

noncomputable section

private def raw {n s : ℕ} (c : DG285.Grid.Circuit n s) : RawCircuit n s :=
  ⟨c.node, c.input, c.input_node, c.node_input, c.output⟩

private theorem raw_eval {n s : ℕ} (c : DG285.Grid.Circuit n s)
    (b : Fin n → Bool) (j : Fin s) : (raw c).eval b j = DG285.Grid.eval c b j := by
  rw [RawCircuit.eval, DG285.Grid.eval]
  change DG285.Grid.compute (c.node j) b _ = DG285.Grid.compute (c.node j) b _
  apply congrArg (DG285.Grid.compute (c.node j) b)
  funext p
  exact raw_eval c b (DG285.Grid.predecessor j p)
termination_by j.val
decreasing_by exact p.isLt

private theorem raw_accepted {n s : ℕ} (c : DG285.Grid.Circuit n s) (b : Fin n → Bool) :
    (raw c).accepted b ↔ DG285.Grid.accepted c b := by
  change (raw c).eval b c.output = true ↔ DG285.Grid.eval c b c.output = true
  rw [raw_eval]

private def arcFactor (i : ℕ) (u : Fin ((i+2)*(i+2)) × Bool) : Factor ℝ (Arc (Vert i)) :=
  if u.2 then Sum.inr (finProdFinEquiv.symm u.1) else Sum.inl 1

private theorem substitute_verifier {i s : ℕ} (c : RawCircuit ((i+2)*(i+2)) s)
    (hc : ∀ bits : Arc (Vert i) → Bool, c.accepted (bits ∘ finProdFinEquiv.symm) ↔
      Hamiltonian (0 : Vert i) (fromIncidence bits)) :
    MvPolynomial.eval₂Hom MvPolynomial.C (fun u => asPoly (arcFactor i u)) (verifierSum c) =
      HC ℝ i := by
  classical
  let e : (Fin ((i+2)*(i+2)) → Bool) ≃ Finset (Arc (Vert i)) :=
    (Equiv.arrowCongr finProdFinEquiv.symm (Equiv.refl Bool)).trans incidenceEquiv.symm
  let ec : {b // c.accepted b} ≃ {C // Hamiltonian (0 : Vert i) C} :=
    Equiv.subtypeEquiv e (by
      intro b
      change c.accepted b ↔ Hamiltonian (0 : Vert i) (fromIncidence (b ∘ finProdFinEquiv))
      rw [← hc]
      simp only [Function.comp_def, Equiv.apply_symm_apply])
  simp only [verifierSum, words, map_sum, map_prod, MvPolynomial.eval₂Hom_X',
    HC, hamiltonianPolynomial]
  apply Fintype.sum_equiv ec
  intro b
  calc
    _ = ∏ a : Arc (Vert i), arcWeight ℝ a (b.val (finProdFinEquiv a)) := by
      apply Fintype.prod_equiv finProdFinEquiv.symm
      intro u
      rw [Equiv.apply_symm_apply]
      cases h : b.val u <;> simp [arcFactor, h, arcWeight, asPoly]
    _ = _ := by
      change _ = ∏ a ∈ fromIncidence (b.val ∘ finProdFinEquiv), MvPolynomial.X a
      rw [fromIncidence, Finset.prod_filter]
      rfl

/-- A nonnegative projection for every verifier of the stated size gives one for cycles. -/
theorem all_cycles {K : Type} [Field K] [Fintype K] {k : ℕ} (i : ℕ)
    (h : RealizesAll K k (512*(i+1)^3)) : PositiveImage K k (HC ℝ i) := by
  obtain ⟨s, c, hs, hc⟩ := verifier_size i
  have hp := (h (raw c) hs).substitute (arcFactor i) (by
    rintro ⟨u, b⟩
    cases b <;> simp [arcFactor, scalar])
  rw [substitute_verifier (raw c) (fun bits => (raw_accepted c _).trans (hc bits))] at hp
  exact hp

#print axioms Andreev.Cuts.all_cycles

end
end Andreev.Cuts
