import WidePull
import WidePoint
import SingleWord
import PointBound

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial

/-- All promised inputs share the same machines. The only extra input
to the construction is a mask with one bit per field element. -/
theorem point_single {I : Type*} (s : I → WideInput)
    (can : ∀ i, (s i).Canonical)
    (room : ∀ i, (48504000000 : ℝ) * (s i).a.s ≤ pointBound (Q (s i).a.f) (s i).cap) :
    ∃ (U : ∀ i, Finset (AdjoinRoot (s i).a.f)) (w : ∀ i, (s i).Table),
      let x := fun i => withRows (s i).raw (s i).a.number (U i)
      WideInput.Timed x s w ∧ WideInput.Cost x s w := by
  have point (i : I) : (s i).Point := by
    have hq : 2 ≤ Q (s i).a.f := (s i).a.hp.out.two_le.trans
      (Nat.le_self_pow (s i).a.irr.out.natDegree_pos.ne' _)
    exact ((point_room hq).mp (room i)).2
  exact (WideInput.point_graph s point).fromWord
    (WideInput.raw_time s can) (fun i => (s i).raw_length)

theorem point_presented {p n m s k : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p))
    [Fact (Irreducible f)] (monic : f.Monic) (c : RawCircuit n m)
    (hs : 2 ≤ s) (hm : m ≤ s) (below : k < Q f)
    (room : (48504000000 : ℝ) * s ≤ pointBound (Q f) k) :
    Nonempty (ReadableTable (AdjoinRoot f) k c.accepted) := by
  have hq : 2 ≤ Q f := (Fact.out : p.Prime).two_le.trans
    (Nat.le_self_pow (Fact.out : Irreducible f).natDegree_pos.ne' _)
  let a := WideInput.ofCircuit f monic s k c hs hm below ((point_room hq).mp room).1
  obtain ⟨_,w,_⟩ := point_single (fun _ : Unit => a) (fun _ => rfl) (fun _ => room)
  exact ⟨w ()⟩

#print axioms point_single
#print axioms point_presented

end Andreev.Bit
