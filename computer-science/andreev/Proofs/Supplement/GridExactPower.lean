import GridMargin
import GridTheta
import GridPrime
import GeneralTower
import HCChain
import VerifierChain

namespace Andreev.Lines

open DG285.Grid DG285.Plane DG285.HCProjection
open DG29.NW DG29.Specialize Andreev.Projection

variable {p n s k : ℕ} {K : Type} [Field K] [Fintype K]

private theorem exact_of_power_room (hp : p.Prime) (c : Circuit n s)
    {m r : ℕ} (hm : m ≠ 0) (hr : 2 ≤ r)
    (card : Fintype.card K = (p^m)^(2*r)) (big : 8*(s-1) < p^m)
    (low : p^m*(s-1) ≤ k) (gap : (p^m)^2 ≤ Fintype.card K-k) :
    DG29.Exact K c k ∧ k < Fintype.card K := by
  letI : Fact p.Prime := ⟨hp⟩
  have card' : Fintype.card K = p^(m*(2*r)) := by rwa [pow_mul]
  letI : CharP K p := grid_prime p _ card'
  have hF := GaloisField.card p m hm
  have hgap : p^m * p^m ≤ Fintype.card K-k := by simpa only [pow_two] using gap
  have pos : 0 < (p^m)^2 := pow_pos (pow_pos hp.pos _) _
  have hk : k < Fintype.card K := by omega
  have room : Room (GaloisField p m) K s k := by
    refine ⟨by rwa [hF], by simpa only [D, hF] using low, ?_⟩
    rw [hF]
    have sum := (Nat.le_sub_iff_add_le (Nat.le_of_lt hk)).mp hgap
    exact (Nat.sub_le _ _).trans (Nat.le_sub_of_add_le (by simpa only [Nat.add_comm] using sum))
  exact ⟨DG29.generalLinesExact p m r hm hr card' c room, hk⟩

/-- The fourth-power choice gives the full exact grid throughout the Johnson window. -/
theorem fourth_exact (hp : p.Prime) (hs : 2 ≤ s) (c : Circuit n s) (cutoff : ℕ)
    (card : Fintype.card K = gridJohnsonPower p cutoff s ^ 4)
    (low : johnson (Fintype.card K) ≤ k) (high : k ≤ Fintype.card K / 3) :
    cutoff < Fintype.card K ∧ gridJohnsonPower p cutoff s ^ 2 ≤ Fintype.card K - k ∧
    (Fintype.card K : ℝ) ≤ (gridJohnsonConstant p cutoff : ℝ) * (s : ℝ)^4 *
      (Real.logb 2 ((s+2 : ℕ) : ℝ))^2 ∧
    DG29.Exact K c k ∧ k < Fintype.card K := by
  obtain ⟨hcut,big,test,bound⟩ := gridJohnsonPower_bounds hp.one_lt hs cutoff
  rw [card] at low high
  obtain ⟨degree,_,gap⟩ := grid_johnson_room hs big test low high
  have full : gridJohnsonPower p cutoff s ^ 2 ≤ Fintype.card K-k := by rwa [card]
  refine ⟨?_, full, by rw [card]; exact bound, ?_⟩
  · rw [card]
    exact hcut.trans_le (Nat.le_self_pow (by decide : 4 ≠ 0) _)
  exact exact_of_power_room hp c (gridJohnsonExponent_pos p cutoff s).ne'
    (r := 2) le_rfl card big degree full

/-- The fixed-fraction window retains all addresses at the prescribed order. -/
theorem theta_exact (hp : p.Prime) (hs : 2 ≤ s) (c : Circuit n s)
    {θ : ℝ} (hθ : 0 < θ) (up : θ < 1)
    (card : Fintype.card K = thetaGridPower p s ^ (2*⌈1/θ⌉₊))
    (window : (Fintype.card K : ℝ)^θ ≤ (min (k+1) (Fintype.card K-k) : ℕ)) :
    thetaGridPower p s ^ 2 ≤ Fintype.card K - k ∧
    DG29.Exact K c k ∧ k < Fintype.card K := by
  rw [card] at window
  obtain ⟨_,hr,big,_,_,_,room⟩ := grid_theta_bounds (k := k) hp hs hθ up
  obtain ⟨degree,_,gap⟩ := room window
  have full : thetaGridPower p s ^ 2 ≤ Fintype.card K-k := by rwa [card]
  exact ⟨full, exact_of_power_room hp c (Nat.succ_ne_zero (Nat.log p (8*(s-1))))
    hr card big degree full⟩

/-- Both consequences use the exact grid at the chosen field and degree. -/
theorem exact_grid_consequences (c : Circuit n s)
    (h : DG29.Exact K c k ∧ k < Fintype.card K) :
    (∀ {I W : Type} (e : (I ⊕ W) ≃ Fin n), Verified c e K k) ∧
    (∀ (R : Type) [Field R] {i : ℕ} (e : Arc (Vert i) ≃ Fin n),
      (∀ bits, accepted c (bits ∘ e.symm) ↔
        Hamiltonian (0 : Vert i) (fromIncidence bits)) →
      IsProjection (nisanWigderson K R k) (HC R i)) := by
  refine ⟨fun e => verified_of_exact c e h.1 h.2, ?_⟩
  intro R _ i e hc
  exact projection_of_exact c (0 : Vert i) e hc h.1

end Andreev.Lines

#print axioms Andreev.Lines.fourth_exact
#print axioms Andreev.Lines.theta_exact
#print axioms Andreev.Lines.exact_grid_consequences
