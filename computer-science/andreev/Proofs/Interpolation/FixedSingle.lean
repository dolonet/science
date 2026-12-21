import FixedGraph
import WidePull

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial

theorem fixed_single {I : Type*} (s : I → WideInput)
    (can : ∀ i, (s i).Canonical)
    (hh : ∀ i, 2 ≤ (s i).a.f.natDegree)
    (bound : ∀ i, (48504000000 : ℝ) * (s i).a.s * Real.logb 2 (Q (s i).a.f) ≤
      fixedMargin (s i).a.p (s i).a.f.natDegree (s i).cap) :
    ∃ w : ∀ i, (s i).Table,
      WideInput.Timed (fun i => (s i).raw) s w ∧
        WideInput.Cost (fun i => (s i).raw) s w := by
  obtain ⟨w, timed, _⟩ := (WideInput.fixed_graph s can hh bound).solve
  have env := WideInput.raw_time s can
  have time := timed.input env
  exact ⟨w, time, time.cost env fun i =>
    (s i).raw_length.trans ((s i).word_length.trans (Nat.mul_le_mul_right _ (by decide)))⟩

theorem fixed_presented {p n m s k : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) (c : RawCircuit n m)
    (hs : 2 ≤ s) (hm : m ≤ s) (below : k < Q f)
    (hh : 2 ≤ f.natDegree)
    (room : (48504000000 : ℝ) * s * Real.logb 2 (Q f) ≤ fixedMargin p f.natDegree k) :
    Nonempty (ReadableTable (AdjoinRoot f) k c.accepted) := by
  let a := WideInput.ofCircuit f monic s k c hs hm below
    (room.trans (fixed_room (Fact.out : p.Prime).two_le))
  obtain ⟨w, _, _⟩ := fixed_single (fun _ : Unit => a) (fun _ => rfl) (fun _ => hh) (fun _ => room)
  exact ⟨w ()⟩

end Andreev.Bit

#print axioms Andreev.Bit.fixed_single
#print axioms Andreev.Bit.fixed_presented
