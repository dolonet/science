import HighSingle
import HighFamily

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial

theorem high_input {p n m s k : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) (c : RawCircuit n m)
    (hs : 2 ≤ s) (hm : m ≤ s) (below : k < Q f)
    (room : (194016000000 : ℝ) * s * Real.logb 2 (Q f) ≤ highMargin (Q f) k) :
    ∃ i : WideInput, i.Canonical ∧ i.a.s = s ∧ i.cap = k ∧ i.a.p = p ∧
      HEq i.a.f f ∧ i.a.n = n ∧ i.a.m = m ∧ HEq i.a.c c := by
  have hq : 2 ≤ Q f := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Fact.out : Irreducible f).natDegree_pos.ne' _)
  let i := WideInput.ofCircuit f monic s k c hs hm below (high_budget hq room).1
  exact ⟨i, rfl, rfl, rfl, rfl, HEq.rfl, rfl, rfl, HEq.rfl⟩

theorem high_input_family (u : UniversalFamily) (s : CircuitSize)
    {p k : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) [Fact (Irreducible f)]
    (monic : f.Monic) (below : k < Q f)
    (room : 4 * (u.constant : ℝ) * programScale s * Real.logb 2 (Q f) ≤ highMargin (Q f) k) :
    ∃ i : WideFamily u, i.size = s ∧ i.k = k ∧ i.p = p ∧ HEq i.f f := by
  have hq : 2 ≤ Q f := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Fact.out : Irreducible f).natDegree_pos.ne' _)
  let i : WideFamily u :=
    { size := s, p := p, f := f, monic := monic, k := k, below := below
      room := (high_budget hq ((high_family_scale u s hq).trans room)).1 }
  exact ⟨i, rfl, rfl, rfl, HEq.rfl⟩

#print axioms high_input
#print axioms high_input_family

end Andreev.Bit
