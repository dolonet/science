import Arms
import Cutoff
import Mathlib.Data.Real.Sqrt

namespace Andreev.Routing

/-- The field size and cutoff margins supply the cardinality and degree budgets
for the arm routing construction. -/
theorem graph_bounds {V E : Type} [Fintype V] [Fintype E] {q k L : ℕ}
    (hl : 1 ≤ L) (hq : (1000000 * (Fintype.card V + Fintype.card E + 1) * L)^2 ≤ q)
    (hk : 1000000 * (Fintype.card V + Fintype.card E + 1) * L ≤ k) :
    5 ≤ q ∧ (2 + 4*(10*L)^2 ≤ q) ∧ Fintype.card (Node V E) ≤ q ∧
      (256 * (Fintype.card (Port E) + 1) * (34*L + 1))^2 ≤ q ∧
      ∀ m : ℕ, m ≤ Fintype.card (Port E) * (2 * (34*L + 1)) →
        6*m ≤ k ∧ (200 : ℝ) * (↑(6*m : ℕ) : ℝ) ≤ Real.sqrt q := by
  let v := Fintype.card V
  let e := Fintype.card E
  let N := v + e + 1
  let B := 1000000 * N * L
  change B^2 ≤ q at hq
  change B ≤ k at hk
  have hN : 1 ≤ N := by dsimp [N]; omega
  have hLNL : L ≤ N * L := Nat.le_mul_of_pos_left _ hN
  have hNNL : N ≤ N * L := Nat.le_mul_of_pos_right _ hl
  have hLB : 21 * L ≤ B := by
    dsimp [B]
    nlinarith only [hLNL]
  have hNB : 2 * N ≤ B := by
    dsimp [B]
    nlinarith only [hNNL]
  have hPort : Fintype.card (Port E) = 3 * e := by simp [Port, e]; omega
  have hNode : Fintype.card (Node V E) ≤ 2 * N := by simp [Node, N, v, e]; omega
  have hBq : B ≤ q := (Nat.le_self_pow (by decide : 2 ≠ 0) B).trans hq
  have hLsq : 1 ≤ L^2 := Nat.pow_le_pow_left hl 2
  have hAddress : 2 + 4*(10*L)^2 ≤ B^2 := by
    exact (show 2 + 4*(10*L)^2 ≤ (21*L)^2 by nlinarith only [hLsq]).trans
      (Nat.pow_le_pow_left hLB 2)
  have hWidth : 34 * L + 1 ≤ 35 * L := by omega
  have hSlots : 3 * e + 1 ≤ 3 * N := by dsimp [N]; omega
  have hPortBudget : 256 * (Fintype.card (Port E) + 1) * (34*L + 1) ≤ B := calc
    _ = 256 * (3 * e + 1) * (34 * L + 1) := by rw [hPort]
    _ ≤ 256 * (3 * N) * (35 * L) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hSlots) hWidth
    _ ≤ B := by dsimp [B]; nlinarith only
  refine ⟨by omega, hAddress.trans hq, hNode.trans (hNB.trans hBq),
    (Nat.pow_le_pow_left hPortBudget 2).trans hq, ?_⟩
  intro m hm
  have hRoute : m ≤ (3 * N) * (2 * (35 * L)) := calc
    _ ≤ (3 * e) * (2 * (34 * L + 1)) := by rwa [hPort] at hm
    _ ≤ _ := Nat.mul_le_mul (by omega) (Nat.mul_le_mul_left _ hWidth)
  have hScale : 200 * (6 * m) ≤ B := by dsimp [B]; nlinarith only [hRoute]
  have hDegree : 6 * m ≤ B := by omega
  refine ⟨hDegree.trans hk, ?_⟩
  have hSq : (200 * (6 * m))^2 ≤ q := (Nat.pow_le_pow_left hScale 2).trans hq
  apply (Real.le_sqrt (by positivity) (by positivity)).2
  exact_mod_cast hSq

#print axioms graph_bounds

end Andreev.Routing
