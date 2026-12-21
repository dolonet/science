import WideOrder

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial

theorem point_input {p n m s k : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) (c : RawCircuit n m)
    (hs : 2 ≤ s) (hm : m ≤ s) (below : k < Q f)
    (room : (48504000000 : ℝ) * s ≤ pointBound (Q f) k) :
    ∃ i : WideInput, i.Canonical ∧ i.a.s = s ∧ i.cap = k ∧ i.a.p = p ∧
      HEq i.a.f f ∧ i.a.n = n ∧ i.a.m = m ∧ HEq i.a.c c := by
  have hq : 2 ≤ Q f := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Fact.out : Irreducible f).natDegree_pos.ne' _)
  let i := WideInput.ofCircuit f monic s k c hs hm below ((point_room hq).mp room).1
  exact ⟨i, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, HEq.rfl⟩

theorem point_input_family (u : UniversalFamily) (s : CircuitSize)
    {p k : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)]
    (monic : f.Monic) (below : k < Q f)
    (room : (u.constant : ℝ) * (((s.val : ℝ) + 2) * Real.logb 2 ((s.val : ℝ) + 2))
      ≤ pointBound (Q f) k) :
    ∃ i : WideFamily u, i.size = s ∧ i.k = k ∧ i.p = p ∧ HEq i.f f := by
  have hq : 2 ≤ Q f := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Fact.out : Irreducible f).natDegree_pos.ne' _)
  unfold UniversalFamily.constant at room
  push_cast at room
  let i : WideFamily u :=
    { size := s, p := p, f := f, monic := monic, k := k, below := below
      room := ((point_room hq).mp ((point_family u s).trans room)).1 }
  exact ⟨i, rfl, rfl, rfl, HEq.rfl⟩

end Andreev.Bit

#print axioms Andreev.Bit.point_input
#print axioms Andreev.Bit.point_input_family
