import PaperRangeInput

namespace Andreev.Paper

open Andreev.Bit Andreev.Network

/-- At fixed field and cap, use the same common circuit for all settings.
A circuit-specific table uses the single-circuit size bound. -/
def TablesAt (u : UniversalFamily) (K : Type) [Field K] (k : ℕ)
    (single : ℕ → Prop) (common : CircuitSize → Prop) : Prop :=
  (∀ {s n m : ℕ}, 2 ≤ s → ∀ c : RawCircuit n m, m ≤ s → single s →
    Nonempty (ReadableTable K k c.accepted)) ∧
  (∀ s : CircuitSize, common s → Nonempty (ReadableTable K k (u.circuit s).accepted))

/-- The square-root gap theorem, with time bounds on the tables obtained
from the actual field and circuit words. No retained-row input is needed. -/
theorem theorem6 :
    ∃ (u : UniversalFamily) (C : ℕ), 0 < C ∧ ProgramTime ∧
      (∀ (K : Type) [Field K] [Fintype K] (k : ℕ), k < Fintype.card K →
        TablesAt u K k
          (fun s => (C : ℝ) * ((s : ℝ) + 2) * Real.logb 2 (Fintype.card K) ≤
            highMargin (Fintype.card K) k)
          (fun s => (C : ℝ) * programScale s * Real.logb 2 (Fintype.card K) ≤
            highMargin (Fintype.card K) k)) ∧
      WideCircuitRuns (fun i => (C : ℝ) * i.scale ≤ highMargin i.q i.k) ∧
      WideFamilyRuns u (fun i => (C : ℝ) * i.scale ≤ highMargin i.q i.k) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨C, pos, factor⟩ := high_factor u
  refine ⟨u, C, pos, ToProgram.order, ?_, ?_, ?_⟩
  · intro K _ _ k below
    refine ⟨?_, ?_⟩
    · intro s n m hs c hm range
      exact high_field hs c hm K below (((factor Fintype.one_lt_card).1 s).trans range)
    · intro s range
      exact high_common u s K below (((factor Fintype.one_lt_card).2 s).trans range)
  · intro I a ha
    have budget (i : I) := ((factor (a i).order_ge_two).1 (a i).s).trans
      (show (C : ℝ) * (((a i).s : ℝ) + 2) * Real.logb 2 (a i).q ≤
        highMargin (a i).q (a i).k by simpa only [RangeCircuit.scale, mul_assoc] using ha i)
    have room (i : I) : (a i).Room := (high_budget (a i).order_ge_two (budget i)).1
    obtain ⟨w, _, cost⟩ := high_single (fun i => (a i).wide (room i))
      (fun i => (a i).wide_canonical (room i)) budget
    exact ⟨room, w, cost⟩
  · intro I a ha
    have budget (i : I) := ((factor (a i).order_ge_two).2 (a i).size).trans
      (show (C : ℝ) * programScale (a i).size * Real.logb 2 (a i).q ≤
        highMargin (a i).q (a i).k by simpa only [RangeFamily.scale, mul_assoc] using ha i)
    have room (i : I) : (a i).Room u :=
      (high_budget (a i).order_ge_two
        ((high_family_scale u (a i).size (a i).order_ge_two).trans (budget i))).1
    obtain ⟨w, cost⟩ := high_family (fun i => (a i).wide u (room i)) budget
    exact ⟨room, w, cost⟩

/-- The characteristic-dependent range for h at least two, with the
same-table determinism guarantee on the given polynomial presentation. -/
theorem theorem7 :
    ∃ (u : UniversalFamily) (C : ℕ), 0 < C ∧ ProgramTime ∧
      (∀ (K : Type) [Field K] [Fintype K] (p h : ℕ) [Fact p.Prime],
        2 ≤ h → Fintype.card K = p^h → ∀ k : ℕ, k < Fintype.card K →
        TablesAt u K k
          (fun s => (C : ℝ) * ((s : ℝ) + 2) * Real.logb 2 (Fintype.card K) ≤ fixedMargin p h k)
          (fun s => (C : ℝ) * programScale s * Real.logb 2 (Fintype.card K) ≤ fixedMargin p h k)) ∧
      WideCircuitRuns (fun i => 2 ≤ i.h ∧ (C : ℝ) * i.scale ≤ fixedMargin i.p i.h i.k) ∧
      WideFamilyRuns u (fun i => 2 ≤ i.h ∧ (C : ℝ) * i.scale ≤ fixedMargin i.p i.h i.k) := by
  obtain ⟨u⟩ := universal_circuit
  obtain ⟨C, pos, factor⟩ := common_factor u
  have hc := (factor (s := 0) (q := 2) le_rfl).2.1
  refine ⟨u, C, pos, ToProgram.order, ?_, ?_, ?_⟩
  · intro K _ _ p h _ hh card k below
    refine ⟨?_, ?_⟩
    · intro s n m hs c hm range
      exact fixed_field hs c hm K p h hh card below
        ((factor (s := s) Fintype.one_lt_card).1.trans range)
    · intro s range
      exact fixed_common u s K p h hh card below
        ((common_program hc s _ Fintype.one_lt_card).trans range)
  · intro I a ha
    have budget (i : I) := ((factor (s := (a i).s) (a i).order_ge_two).1).trans
      (show (C : ℝ) * (((a i).s : ℝ) + 2) * Real.logb 2 (a i).q ≤
        fixedMargin (a i).p (a i).h (a i).k by simpa only [RangeCircuit.scale, mul_assoc] using (ha i).2)
    have room (i : I) : (a i).Room := (budget i).trans (fixed_room (a i).hp.out.two_le)
    obtain ⟨w, _, cost⟩ := fixed_single (fun i => (a i).wide (room i))
      (fun i => (a i).wide_canonical (room i)) (fun i => (ha i).1) budget
    exact ⟨room, w, cost⟩
  · intro I a ha
    have budget (i : I) := (common_program hc (a i).size (a i).q (a i).order_ge_two).trans
      (show (C : ℝ) * programScale (a i).size * Real.logb 2 (a i).q ≤
        fixedMargin (a i).p (a i).h (a i).k by simpa only [RangeFamily.scale, mul_assoc] using (ha i).2)
    have room (i : I) : (a i).Room u :=
      ((fixed_scale u (a i).size (a i).order_ge_two).trans (budget i)).trans
        (fixed_room (a i).hp.out.two_le)
    obtain ⟨w, cost⟩ := fixed_family (fun i => (a i).wide u (room i))
      (fun i => (ha i).1) budget
    exact ⟨room, w, cost⟩

#print axioms theorem6
#print axioms theorem7

end Andreev.Paper
