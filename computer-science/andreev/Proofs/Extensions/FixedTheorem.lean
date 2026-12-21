import CommonFactor
import FixedField

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

/-- The characteristic-dependent bound. Neither machine input includes a row mask. -/
theorem characteristic_bound :
    ∃ (u : UniversalFamily) (C : ℕ), 0 < C ∧
    OrderTime (fun i => i.size.val) ToProgram.word (fun i => List.ofFn i.bits) ∧
    (∀ (K : Type) [Field K] [Fintype K] (p h : ℕ) [Fact p.Prime],
      2 ≤ h → Fintype.card K = p^h → ∀ k : ℕ, k < Fintype.card K →
      (∀ {s n m : ℕ}, 2 ≤ s → ∀ c : RawCircuit n m, m ≤ s →
        (C : ℝ) * ((s : ℝ)+2) * Real.logb 2 (Fintype.card K) ≤ fixedMargin p h k →
          Nonempty (ReadableTable K k c.accepted)) ∧
      (∀ s : CircuitSize, (C : ℝ) * programScale s * Real.logb 2 (Fintype.card K) ≤
        fixedMargin p h k → Nonempty (ReadableTable K k (u.circuit s).accepted))) ∧
    (∀ {I : Type} (s : I → WideInput), (∀ i, (s i).Canonical) →
      (∀ i, 2 ≤ (s i).a.f.natDegree) →
      (∀ i, (C : ℝ) * (((s i).a.s : ℝ)+2) * Real.logb 2 (Q (s i).a.f) ≤
        fixedMargin (s i).a.p (s i).a.f.natDegree (s i).cap) →
      ∃ w : ∀ i, (s i).Table, WideInput.Cost (fun i => (s i).raw) s w) ∧
    (∀ {I : Type} (s : I → WideFamily u), (∀ i, 2 ≤ (s i).f.natDegree) →
      (∀ i, (C : ℝ) * programScale (s i).size * Real.logb 2 (Q (s i).f) ≤
        fixedMargin (s i).p (s i).f.natDegree (s i).k) →
      ∃ w : ∀ i, (s i).Table, WideFamily.Cost (fun i => (s i).word) s w) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨C, pos, factor⟩ := common_factor u
  have hc := (factor (s := 0) (q := 2) le_rfl).2.1
  refine ⟨u,C,pos,ToProgram.order,?_,?_,?_⟩
  · intro K _ _ p h _ hh card k below
    constructor
    · intro s n m hs c hm room
      exact fixed_field hs c hm K p h hh card below
        ((factor (s := s) Fintype.one_lt_card).1.trans room)
    · intro s room
      exact fixed_common u s K p h hh card below
        ((common_program hc s _ Fintype.one_lt_card).trans room)
  · intro I s can hh room
    have order (i : I) : 2 ≤ Q (s i).a.f :=
      (s i).a.hp.out.two_le.trans (Nat.le_self_pow (by have := hh i; omega) _)
    obtain ⟨w,_,cost⟩ := fixed_single s can hh fun i =>
      (factor (s := (s i).a.s) (order i)).1.trans (room i)
    exact ⟨w,cost⟩
  · intro I s hh room
    apply fixed_family s hh
    intro i
    have order : 2 ≤ Q (s i).f :=
      (s i).hp.out.two_le.trans (Nat.le_self_pow (by have := hh i; omega) _)
    exact (common_program hc _ _ order).trans (room i)

#print axioms characteristic_bound

end Andreev.Bit
