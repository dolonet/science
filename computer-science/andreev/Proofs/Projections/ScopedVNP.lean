import JohnsonVNP

namespace Andreev.VNP

open DG29.NW DG285.Plane Andreev.Network
open scoped Classical

private theorem sequence_gap {q k : ℕ → ℕ} {B : ℕ}
    (hk : ∀ j, B ≤ q j → johnson (q j) ≤ k (q j) ∧ k (q j) ≤ q j / 3) :
    ∃ (k' : ℕ → ℕ) (M : ℕ), (∀ j, k' (q j) = k (q j)) ∧ ∀ t ≥ M,
      (t : ℝ)^((1 : ℝ)/3) ≤ min ((k' t : ℝ)+1) ((t : ℝ)-k' t) := by
  let k' (t : ℕ) := if t ∈ Set.range q then k t else johnson t
  have h : ∀ t ≥ max B 2, johnson t ≤ k' t ∧ k' t ≤ t/3 := by
    intro t ht
    obtain ⟨hb,htwo⟩ := max_le_iff.mp ht
    dsimp only [k']
    split
    · rename_i mem
      obtain ⟨j,rfl⟩ := mem
      exact hk j hb
    · exact johnson_range t htwo
  obtain ⟨M, gap⟩ := eventual_gap k' h
  exact ⟨k', M, fun j => if_pos ⟨j,rfl⟩, gap⟩

private theorem window_change {q k k' : ℕ → ℕ} (same : ∀ j, k' (q j) = k (q j))
    (h : DegreeWindow q k') : DegreeWindow q k := by
  obtain ⟨A,θ,a,b,c,N,hw⟩ := h
  refine ⟨A,θ,a,b,c,N,fun t ht => ?_⟩
  obtain ⟨j,hj,hq,hd⟩ := hw t ht
  exact ⟨j,hj,hq,by rwa [same] at hd⟩

/-- Only the orders occurring in the chosen sequence are constrained. -/
theorem prime_scoped (R : Type) [Field R] (k : ℕ → ℕ)
    (below : ∀ j, k (primeAt j) < primeAt j) {B : ℕ}
    (hk : ∀ j, B ≤ primeAt j → johnson (primeAt j) ≤ k (primeAt j) ∧ k (primeAt j) ≤ primeAt j/3) :
    Complete (PrimeNW R k) := by
  obtain ⟨k',M,same,gap⟩ := sequence_gap (q := primeAt) (k := k) hk
  exact prime_complete R k below (window_change same
    (prime_orders (θ := (1:ℝ)/3) (by norm_num) (by norm_num) k' M gap))

theorem power_scoped (p : ℕ) [Fact p.Prime] (R : Type) [Field R] (k : ℕ → ℕ)
    (below : ∀ j, k (Fintype.card (extIndex p j)) < Fintype.card (extIndex p j)) {B : ℕ}
    (hk : ∀ j, let q := Fintype.card (extIndex p j);
               B ≤ q → johnson q ≤ k q ∧ k q ≤ q/3) :
    Complete (ExtNW p R k) := by
  obtain ⟨k',M,same,gap⟩ := sequence_gap (q := fun j => Fintype.card (extIndex p j)) (k := k) hk
  exact extension_complete p R k below (window_change same
    (power_orders p (θ := (1:ℝ)/3) (by norm_num) (by norm_num) k' M gap))

#print axioms prime_scoped
#print axioms power_scoped

end Andreev.VNP
