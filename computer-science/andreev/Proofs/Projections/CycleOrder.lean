import TourMargin
import TourPower
import TourRecords
import TourBinomial
import FrequentOrders

namespace Andreev.Cuts

open DG29.NW

variable {K : Type} [Field K] [Fintype K] {k : ℕ}

theorem cycle_order (n : ℕ) (hm : 3 ≤ n+2) (hk : k < Fintype.card K)
    (proj : PositiveImage K k (HC ℝ n)) :
    n+2 ≤ Fintype.card K ∧ ((n+2 : ℕ) : ℝ) ≤ 3 * cutMargin (Fintype.card K) k := by
  have b := cycle_bounds (0 : Vert n) (by simpa only [Vert, Fintype.card_fin] using hm) hk proj
  simp only [Vert, Fintype.card_fin] at b
  exact ⟨b.1, tour_margin _ _ _ hm b.1 b.2.1 b.2.2⟩

theorem cycle_ratio (n : ℕ) (hk : k < Fintype.card K)
    (proj : PositiveImage K k (HC ℝ n)) (j : ℕ) (hj : 0 < j) (high : j < n+2) :
    j * (n+2-j) * (n+2).choose j ≤ Fintype.card K ^ (Fintype.card K - k) * (n+2) := by
  apply tour_ratio _ _ _ hj high
  simpa only [Vert, Fintype.card_fin] using
    tour_records (0 : Vert n) hk proj j hj (by simpa only [Vert, Fintype.card_fin])

#print axioms cycle_order
#print axioms cycle_ratio

end Andreev.Cuts
