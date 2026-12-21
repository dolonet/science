import FieldWitness
import PaperRoom

namespace Andreev.Network

open DG285.Grid DG29.NW Andreev.Routing

/-- Existence and readout in the parameter range of Theorem 1 for
characteristic at least five. The size parameter is an upper bound. -/
theorem paper_field {s n m k : ℕ} (hs : 2 ≤ s) (c : Circuit n m) (hm : m ≤ s)
    (K : Type) [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p] (hp : 5 ≤ p)
    (h : (8084000000 : ℝ) * s * Real.logb 2 (Fintype.card K) ≤
      min (k : ℝ) (Real.sqrt (Fintype.card K))) (hu : k ≤ Fintype.card K / 3) :
    Nonempty (CircuitListWitness K c k) := by
  have hh : (4 * ((2021000000 : ℕ) : ℝ)) * s * Real.logb 2 (Fintype.card K) ≤
      min (k : ℝ) (Real.sqrt (Fintype.card K)) := by norm_num; exact le_min_iff.mp h
  obtain ⟨L,hl,hlen,hq,hk⟩ := paper_room 2021000000 hs Fintype.one_lt_card hh
  have bound : 2021000000 * (m + 1) * L ≤ 2021000000 * (s + 1) * L :=
    Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.succ_le_succ hm))
  exact field_witness c K hp hl hlen ((Nat.pow_le_pow_left bound 2).trans hq) (bound.trans hk) hu

#print axioms paper_field

end Andreev.Network
