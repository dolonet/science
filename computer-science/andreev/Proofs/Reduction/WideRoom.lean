import WideInput
import WideBudget

namespace Andreev.Bit.WideInput

open Andreev.Network DG285.Membership.FieldInput Polynomial

attribute [local instance] BuildInput.fieldFin

/-- No hypothesis about the field presentation is needed beyond the
presentation itself and the numerical lower margins for the graph. -/
def ofCircuit {p n m : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) (s k : ℕ) (c : RawCircuit n m)
    (hs : 2 ≤ s) (hm : m ≤ s) (below : k < Q f)
    (room : (48504000000 : ℝ) * s * Real.logb 2 (Q f) ≤ min (k : ℝ) (Real.sqrt (Q f))) :
    WideInput :=
  let hq : 2 ≤ Q f := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Fact.out : Irreducible f).natDegree_pos.ne' _)
  { a := { n := n, m := m, s := s, c := c, hs := hs, hm := hm, p := p, f := f
           monic := monic, k := min k (Q f / 3), room := wide_cutoff hs hq room
           upper := min_le_right _ _ }
    cap := k
    inc := min_le_left _ _
    below := below }

theorem Point.gap {i : WideInput} (point : i.Point) : i.Gap := by
  have hc : Fintype.card (AdjoinRoot i.a.f) = Q i.a.f := card_residue _ _
  have hq : 2 ≤ Q i.a.f := hc ▸ Fintype.one_lt_card
  have room : (48504000000 : ℝ) * i.a.s * Real.logb 2 (Q i.a.f) ≤
      min (i.cap : ℝ) (Real.sqrt (Q i.a.f)) :=
    i.a.room.trans (min_le_min (Nat.cast_le.mpr i.inc) le_rfl)
  unfold Gap BuildInput.width
  rw [hc]
  exact (wide_budget i.a.hs hq room point).2

#print axioms ofCircuit
#print axioms Point.gap

end Andreev.Bit.WideInput
