import CompactConstruction
import CostMatch

namespace Andreev.Paper

open Andreev.Bit Andreev.Cost Andreev.Unroll DG29.TraceControls DG285.Membership.FieldInput
open Polynomial FiniteDimensional

/-- The trace constructions require a represented field of square binary order.
The size and cap comparisons with the field order are derived from the gap. -/
structure TraceParameters where
  s : ℕ
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]
  k : ℕ
  m : ℕ
  order : Q f = 4 ^ m
  size : 2 ≤ s

attribute [instance] TraceParameters.hp TraceParameters.irr

abbrev TraceParameters.input (a : TraceParameters) {C : ℕ} (pos : 0 < C)
    (gap : (C : ℝ) * a.s ≤ (Q a.f : ℝ) - a.k) : TraceInput :=
  let h := trace_input_limits a.size pos gap
  ⟨a.s, a.p, a.f, a.monic, a.k, a.m, a.order, a.size, h.1, h.2⟩

/-- The first upper bound, including machines that build the table and
implement both directions of its local readout bijection. -/
def SeparateTrace (C : ℕ) (pos : 0 < C) : Prop :=
  ∀ (num : Numbering Bit) {I : Type} (a : I → TraceParameters) (src : ∀ i, TraceSource (a i).s),
    (∀ i, (C : ℝ) * (a i).s ≤ min ((a i).k : ℝ) (Real.sqrt (Q (a i).f))) →
    ∀ gap : (∀ i, (C : ℝ) * (a i).s ≤ (Q (a i).f : ℝ) - (a i).k),
    let f (i : I) := (a i).input pos (gap i)
    letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
    letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
      binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).order)
    letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun _ => ZMod.algebra _ _
    ∃ t : ∀ i, TraceTable (AdjoinRoot (a i).f) (Fin 0) (src i).n (a i).k
        (fun _ x => (src i).C.accepted x),
      DirectCost (fun i => wordPair (f i).word (circuitWord (src i).C))
        (fun i => (f i).number) num t

/-- Each opened switch list is a translate of a binary codimension-one subspace. -/
def SwitchHyperplanes {K W : Type} [Field K] [Algebra Bit K] {s k : ℕ}
    {accepts : (W → Bit) → (Fin s → Bool) → Prop}
    (t : TraceTable K W s k accepts) : Prop :=
  ∀ j (u : W → Bit),
    finrank Bit ↥(LinearMap.ker (t.plane j)) + 1 = finrank Bit K ∧
      ∃ z : K, ∀ x : K, x ∈ t.rows u (t.switch j) ↔ x - z ∈ LinearMap.ker (t.plane j)

theorem switchHyperplanes {K W : Type} [Field K] [Fintype K] [Algebra Bit K] {s k : ℕ}
    {accepts : (W → Bit) → (Fin s → Bool) → Prop} (t : TraceTable K W s k accepts) :
    SwitchHyperplanes t := by
  classical
  letI : Module.Finite Bit K := ⟨⟨Finset.univ, by rw [Finset.coe_univ, Submodule.span_univ]⟩⟩
  intro j u
  have rank := (t.plane j).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr (t.onto j), finrank_top, finrank_self, add_comm] at rank
  obtain ⟨z, hz⟩ := t.onto j (u j)
  exact ⟨rank, z, fun x => by
    rw [t.control, LinearMap.mem_ker, map_sub, hz, sub_eq_zero]⟩

/-- The second upper bound, using surjective binary switch functionals
and the exact number of compact program bits. -/
def UniversalTrace (C B : ℕ) (pos : 0 < C) : Prop :=
  ∀ (num : Numbering Bit) {I : Type} (a : I → TraceParameters),
    (∀ i, (C : ℝ) * (a i).s ≤ min ((a i).k : ℝ) (Real.sqrt (Q (a i).f))) →
    ∀ gap : (∀ i, (C : ℝ) * (a i).s * Real.logb 2 (a i).s ≤ (Q (a i).f : ℝ) - (a i).k),
    let f (i : I) := (a i).input pos (trace_input_gap (a i).size (gap i))
    letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
    letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
      binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).order)
    letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun _ => ZMod.algebra _ _
    ∃ r : ∀ i, TraceSolution (AdjoinRoot (a i).f) (a i).s (a i).k,
      TraceCost (fun i => (f i).word) (fun i => (f i).number) num r ∧
      ∀ i, (r i).Small B ∧ SwitchHyperplanes (r i).table ∧
        (r i).index.size = Compact.count (a i).s (networkDepth (a i).s) ∧
        ((a i).s : ℝ) * Real.logb 2 (a i).s ≤ (r i).index.size ∧
        ((r i).index.size : ℝ) ≤ 418 * (a i).s * Real.logb 2 (a i).s

/-- The lower bound for all catalogues over all finite fields.
Only the degree-gap bound requires switch coverage. -/
def TraceConverse : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ {s k b B : ℕ} {K : Type} [Field K] [Fintype K]
      (t : Catalogue K k s b B), N ≤ s →
      (1 - ε) * s * Real.logb 2 s ≤ b ∧
      ((∀ j y, y ∈ t.lists j false ∨ y ∈ t.lists j true) →
        (1 - ε) * s * Real.logb 2 s ≤ (Fintype.card K : ℝ) - k)

/-- Theorem 3. Both constructions use the same constant in their size and
gap hypotheses, and the converse has no data-width hypothesis. -/
theorem theorem3 :
    (∃ (C B : ℕ) (pos : 0 < C), SeparateTrace C pos ∧ UniversalTrace C B pos) ∧
      TraceConverse := by
  obtain ⟨⟨C,B,pos,sep,common⟩, converse⟩ := Compact.trace_theorem
  refine ⟨⟨C,B,pos,?_,?_⟩,?_⟩
  · intro num I a src wide gap
    obtain ⟨t, _, time⟩ := sep num (fun i => (a i).input pos (gap i)) src wide gap
    exact ⟨t,time⟩
  · intro num I a wide gap
    letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
    letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
      binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).order)
    letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun _ => ZMod.algebra _ _
    obtain ⟨r, _, time, bounds⟩ :=
      common num (fun i => (a i).input pos (trace_input_gap (a i).size (gap i))) wide gap
    refine ⟨r,time,fun i => ?_⟩
    obtain ⟨small, count, lo, hi⟩ := bounds i
    exact ⟨small, switchHyperplanes (r i).table, count, lo, hi⟩
  · classical
    intro ε small
    obtain ⟨N, lower⟩ := converse ε small
    refine ⟨N, ?_⟩
    intro s k b B K _ _ t hs
    obtain ⟨switches, gap⟩ := lower t.asTable hs t.universal
    rw [t.positions_card] at switches
    exact ⟨switches, fun cover => (gap (t.covering cover) t.unique_readout).trans (by linarith)⟩

#print axioms theorem3

end Andreev.Paper
