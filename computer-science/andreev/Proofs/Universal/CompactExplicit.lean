import FamilyCompactRange
import TraceTheorem

namespace Andreev.Bit.Compact

open DG29.TraceControls DG285.Membership.FieldInput Andreev.Unroll DG285.ProgramCost Andreev.Cost

/-- Uniform construction, programming and both maps for the exact number
of switches. All costs refer to the order of the field on explicit words. -/
def OrderBound (C B : ℕ) : Prop :=
  ∀ (num : Numbering Bit) {I : Type} (a : I → TraceInput),
      (∀ i, (C : ℝ) * (a i).s ≤ min ((a i).k : ℝ) (Real.sqrt (Q (a i).f))) →
      (∀ i, (C : ℝ) * (a i).s * Real.logb 2 (a i).s ≤ (Q (a i).f : ℝ) - (a i).k) →
      letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
      letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
        binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).card)
      letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun _ => ZMod.algebra _ _
      ∃ r : ∀ i, TraceSolution (AdjoinRoot (a i).f) (a i).s (a i).k,
        TraceOrder (fun i => (a i).word) (fun i => (a i).number) num r ∧
        TraceCost (fun i => (a i).word) (fun i => (a i).number) num r ∧
        ∀ i, (r i).Small B ∧
          (r i).index.size = count (a i).s (networkDepth (a i).s) ∧
          ((a i).s : ℝ) * Real.logb 2 (a i).s ≤ (r i).index.size ∧
          ((r i).index.size : ℝ) ≤ 418 * (a i).s * Real.logb 2 (a i).s

theorem Family.explicit (v : Family) : ∃ C B : ℕ, 0 < C ∧ OrderBound C B := by
  obtain ⟨C, B, positive, construction⟩ := Family.construction.{0} v
  refine ⟨C, B, positive, ?_⟩
  intro num I a wide gap
  letI : ∀ i, Fintype (AdjoinRoot (a i).f) := fun i => residueFintype (a i).f (a i).monic
  letI : ∀ i, CharP (AdjoinRoot (a i).f) 2 := fun i =>
    binary_char_of_order ((card_residue (a i).f (a i).monic).trans (a i).card)
  letI : ∀ i, Algebra Bit (AdjoinRoot (a i).f) := fun i => ZMod.algebra _ _
  have fieldCard (i : I) : Fintype.card (AdjoinRoot (a i).f) = Q (a i).f :=
    card_residue (a i).f (a i).monic
  have self := WordTime.self (fun i => (a i).word)
  obtain ⟨r, order, bounds⟩ := construction (TraceInput.field_time.pull a self)
    (fun i => (fieldCard i).trans (a i).card) num self.left self.right.right.right
    (fun i => (a i).hs) (fun i => by rw [fieldCard i]; exact wide i)
    (fun i => by rw [fieldCard i]; exact gap i)
  refine ⟨r, order, order.cost ?_ (fun i => (a i).below) (fun i => (a i).hs)
    (fun i => (a i).size), bounds⟩
  intro i
  exact ((a i).word_length).trans (Nat.mul_le_mul_right _ (by decide))

/-- Both upper bounds with a common constant, and the converse for
arbitrary covering lists, including fields of odd characteristic. -/
theorem Family.trace (v : Family) :
    (∃ C B : ℕ, 0 < C ∧ SeparateTraceBound C ∧ OrderBound C B) ∧
    ∀ ε : ℝ, 0 < ε →
    ∃ N : ℕ, ∀ {s k : ℕ} {K : Type*} [Field K] [Fintype K] [DecidableEq K]
      {S : Finset K} (T : Table S s), N ≤ s → Universal T k →
      (1 - ε) * s * Real.logb 2 s ≤ S.card ∧
      (k < Fintype.card K → Covering T → UniqueReadout T k →
        (1 - ε) * s * Real.logb 2 s ≤ (Fintype.card K : ℝ) - k - 1) := by
  refine ⟨?_, trace_converse⟩
  obtain ⟨A,B,pos,common⟩ := v.explicit
  let C := max A (2^40)
  have large : (2:ℝ)^40 ≤ (C:ℝ) := by
    exact_mod_cast (show (2:ℕ)^40 ≤ C from le_max_right _ _)
  have base : (A:ℝ) ≤ C := by exact_mod_cast (show A ≤ C from le_max_left _ _)
  refine ⟨C,B,pos.trans_le (le_max_left _ _),?_,?_⟩
  · intro num I a c wide gap
    have bounds := fun i => separate_limits (k := (a i).k) (s := (a i).s) (a i).card
      ((mul_le_mul_of_nonneg_right large (Nat.cast_nonneg _)).trans (wide i))
      ((mul_le_mul_of_nonneg_right large (Nat.cast_nonneg _)).trans (gap i))
    exact separate_explicit num a c (fun i => (bounds i).1)
      (fun i => (bounds i).2.1) (fun i => (bounds i).2.2)
  · intro num I a wide gap
    refine common num a (fun i => (mul_le_mul_of_nonneg_right base
      (Nat.cast_nonneg _)).trans (wide i)) ?_
    intro i
    have sl : (1:ℝ) < (a i).s := by exact_mod_cast (show 1 < (a i).s from (a i).hs)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right base (Nat.cast_nonneg _))
      (Real.logb_pos (by norm_num : (1:ℝ) < 2) sl).le).trans (gap i)

/-- Forgetting the exact count gives the common bound used by the
field-size and cost arguments, without a change of table. -/
theorem OrderBound.weaken {C B : ℕ} (h : OrderBound C B) : CommonTraceBound C B := by
  intro num I a wide gap
  obtain ⟨r,time,cost,ok⟩ := h num a wide gap
  refine ⟨r,time,cost,fun i => ⟨(ok i).1, (ok i).2.2.1, (ok i).2.2.2.trans ?_⟩⟩
  have sl : (1:ℝ) < (a i).s := by exact_mod_cast (show 1 < (a i).s from (a i).hs)
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (by norm_num) (Nat.cast_nonneg _))
    (Real.logb_pos (by norm_num : (1:ℝ) < 2) sl).le

#print axioms OrderBound
#print axioms Family.explicit
#print axioms Family.trace
#print axioms OrderBound.weaken

end Andreev.Bit.Compact
