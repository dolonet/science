import HighFactor
import HighField

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

/-- Deterministic construction in the square-root range over every finite field. -/
theorem high_theorem :
    ∃ (u : UniversalFamily) (C : ℕ), 0 < C ∧
    OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits) ∧
    (∀ (K : Type) [Field K] [Fintype K] (k : ℕ), k < Fintype.card K →
      (∀ {s n m : ℕ}, 2 ≤ s → ∀ c : RawCircuit n m, m ≤ s →
        (C : ℝ) * ((s : ℝ)+2) * Real.logb 2 (Fintype.card K) ≤ highMargin (Fintype.card K) k →
          Nonempty (ReadableTable K k c.accepted)) ∧
      (∀ s : CircuitSize, (C : ℝ) * programScale s * Real.logb 2 (Fintype.card K) ≤
        highMargin (Fintype.card K) k → Nonempty (ReadableTable K k (u.circuit s).accepted))) ∧
    (∀ {I : Type} (s : I → WideInput), (∀ i, (s i).Canonical) →
      (∀ i, (C : ℝ) * (((s i).a.s : ℝ)+2) * Real.logb 2 (Q (s i).a.f) ≤
        highMargin (Q (s i).a.f) (s i).cap) →
      ∃ w : ∀ i, (s i).Table, WideInput.Cost (fun i => (s i).raw) s w) ∧
    (∀ {I : Type} (s : I → WideFamily u),
      (∀ i, (C : ℝ) * programScale (s i).size * Real.logb 2 (Q (s i).f) ≤
        highMargin (Q (s i).f) (s i).k) →
      ∃ w : ∀ i, (s i).Table, WideFamily.Cost (fun i => (s i).word) s w) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨C, pos, factor⟩ := high_factor u
  refine ⟨u,C,pos,ToProgram.order,?_,?_,?_⟩
  · intro K _ _ k below
    constructor
    · intro s n m hs c hm room
      exact high_field hs c hm K below (((factor Fintype.one_lt_card).1 s).trans room)
    · intro s room
      exact high_common u s K below (((factor Fintype.one_lt_card).2 s).trans room)
  · intro I s can room
    have order (i : I) : 2 ≤ Q (s i).a.f :=
      (s i).a.hp.out.two_le.trans
        (Nat.le_self_pow (Fact.out : Irreducible (s i).a.f).natDegree_pos.ne' _)
    obtain ⟨w,_,cost⟩ := high_single s can fun i =>
      ((factor (order i)).1 _).trans (room i)
    exact ⟨w,cost⟩
  · intro I s room
    apply high_family s
    intro i
    have order : 2 ≤ Q (s i).f :=
      (s i).size.property.trans ((Nat.le_add_left _ _).trans (s i).inputs)
    exact ((factor order).2 _).trans (room i)

#print axioms high_theorem

end Andreev.Bit
