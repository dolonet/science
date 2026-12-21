import HighGraph
import WidePull
import SingleWord

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial

theorem high_single {I : Type*} (s : I → WideInput)
    (can : ∀ i, (s i).Canonical)
    (bound : ∀ i, (194016000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
      highMargin (Q (s i).a.f) (s i).cap) :
    ∃ w : ∀ i, (s i).Table,
      WideInput.Timed (fun i => (s i).raw) s w ∧
        WideInput.Cost (fun i => (s i).raw) s w := by
  obtain ⟨w, timed, _⟩ := (WideInput.high_graph s bound).solve
  have env := WideInput.raw_time s can
  have time := timed.input env
  exact ⟨w, time, time.cost env fun i =>
    (s i).raw_length.trans ((s i).word_length.trans (Nat.mul_le_mul_right _ (by decide)))⟩

theorem high_presented {p n m s k : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) (c : RawCircuit n m)
    (hs : 2 ≤ s) (hm : m ≤ s) (below : k < Q f)
    (room : (194016000000 : ℝ) * s * Real.logb 2 (Q f) ≤ highMargin (Q f) k) :
    Nonempty (ReadableTable (AdjoinRoot f) k c.accepted) := by
  have hq : 2 ≤ Q f := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Fact.out : Irreducible f).natDegree_pos.ne' _)
  let a := WideInput.ofCircuit f monic s k c hs hm below (high_budget hq room).1
  obtain ⟨w, _, _⟩ := high_single (fun _ : Unit => a) (fun _ => rfl) (fun _ => room)
  exact ⟨w ()⟩

end Andreev.Bit

#print axioms Andreev.Bit.high_single
#print axioms Andreev.Bit.high_presented
