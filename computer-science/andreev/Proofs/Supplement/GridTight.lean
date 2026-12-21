import GridMargin
import GridTheta
import GridField

namespace Andreev.Lines

open DG285.Plane Andreev.Network

variable {p s n m : ℕ} (hp : p.Prime) (hs : 2 ≤ s)
  (c : RawCircuit n m) (hm : m ≤ s)

theorem fourth_table (cutoff : ℕ) {k : ℕ} (K : Type) [Field K] [Fintype K]
    (card : Fintype.card K = gridJohnsonPower p cutoff s ^ 4)
    (low : johnson (Fintype.card K) ≤ k) (high : k ≤ Fintype.card K / 3) :
    cutoff < Fintype.card K ∧ gridJohnsonPower p cutoff s ^ 2 ≤ Fintype.card K - k ∧
    (Fintype.card K : ℝ) ≤ (gridJohnsonConstant p cutoff : ℝ) * (s : ℝ)^4 *
      (Real.logb 2 ((s+2 : ℕ) : ℝ))^2 ∧
    ∃ a : ReadableTable K k c.accepted, ∀ i b, (a.symbols i b).card = 1 := by
  obtain ⟨hcut,big,test,bound⟩ := gridJohnsonPower_bounds hp.one_lt hs cutoff
  rw [card] at low high
  obtain ⟨hl,hg,hfull⟩ := grid_johnson_room hs big test low high
  have ispow := (isPrimePow_nat_iff (gridJohnsonPower p cutoff s)).mpr
    ⟨p,_,hp,gridJohnsonExponent_pos p cutoff s,rfl⟩
  rw [card]
  exact ⟨hcut.trans_le (Nat.le_self_pow (by decide : 4 ≠ 0) _),hfull,bound,
    grid_field hs c hm K _ 2 ispow le_rfl card big hl (by rwa [card])⟩

theorem theta_table {θ : ℝ} (hθ : 0 < θ) (up : θ < 1) {k : ℕ}
    (K : Type) [Field K] [Fintype K]
    (card : Fintype.card K = thetaGridPower p s ^ (2*⌈1/θ⌉₊))
    (window : (Fintype.card K : ℝ)^θ ≤ (min (k+1) (Fintype.card K-k) : ℕ)) :
    thetaGridPower p s ^ 2 ≤ Fintype.card K - k ∧
    ∃ a : ReadableTable K k c.accepted, ∀ i b, (a.symbols i b).card = 1 := by
  rw [card] at window
  obtain ⟨pow,hr,big,_,_,_,room⟩ := grid_theta_bounds (k := k) hp hs hθ up
  obtain ⟨hl,hg,hfull⟩ := room window
  exact ⟨by rwa [card],grid_field hs c hm K _ _ pow hr card big hl (by rwa [card])⟩

#print axioms fourth_table
#print axioms theta_table

end Andreev.Lines
