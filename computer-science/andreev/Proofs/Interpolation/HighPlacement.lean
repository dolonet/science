import HighMargin
import WideRoom

namespace Andreev.Bit.WideInput

open DG285.Membership.FieldInput

attribute [local instance] BuildInput.fieldFin

theorem high_placement (i : WideInput) {m : ℕ}
    (room : (194016000000 : ℝ) * i.a.s * Real.logb 2 (Q i.a.f) ≤ highMargin (Q i.a.f) i.cap)
    (size : 1000 * m ≤ 12126000000 * (i.a.s+1) * i.a.width) :
    3000 * (m : ℝ) ≤ Real.sqrt (Fintype.card (AdjoinRoot i.a.f)) ∧
    1000 * (m : ℝ) * Real.sqrt (Fintype.card (AdjoinRoot i.a.f)) + i.cap ≤
      Fintype.card (AdjoinRoot i.a.f) := by
  have hc : Fintype.card (AdjoinRoot i.a.f) = Q i.a.f := card_residue _ i.a.monic
  have hq : 2 ≤ Q i.a.f := hc ▸ Fintype.one_lt_card
  rw [hc]
  unfold BuildInput.width at size
  rw [hc] at size
  exact (high_budget hq room).2.2 m i.a.hs size

#print axioms Andreev.Bit.WideInput.high_placement

end Andreev.Bit.WideInput
