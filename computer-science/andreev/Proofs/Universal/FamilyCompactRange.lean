import FamilyCompactDirect
import TracePick
import TraceGapTime
import PanelGap
import TraceReal

namespace Andreev.Bit.Compact

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {m s cap : I → ℕ} {B : ℕ}

def Family.traceConstant (u : Family) : ℕ := 2^41 * (u.directGap + 1)

/-- Select the whole construction by the same decidable gap test in all
four time guarantees. Both branches use the same number of switches. -/
theorem Family.traceRange (u : Family) (linear : Linear B)
    (h : FieldTime x k) (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit)
    (ss : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (hs : ∀ i, 2 ≤ s i)
    (wide : ∀ i, u.traceConstant * s i ≤ 2^m i) (low : ∀ i, u.traceConstant * s i ≤ cap i)
    (high : ∀ i, u.traceConstant * s i * (Nat.log 2 (s i) + 1) ≤ Fintype.card (K i) - cap i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small B ∧ (r i).index.size = count (s i) (networkDepth (s i)) := by
  let p := fun i => 2^40 * s i * m i ≤ Fintype.card (K i) - cap i
  have bounds := fun i => trace_gap u.directGap_pos (hs i) (wide i) (low i)
    (show u.traceConstant * s i * (Nat.log 2 (s i) + 1) ≤ 4^m i - cap i by
      rw [← card i]
      exact high i)
  refine TraceOrder.pick (p := p) (h.size.traceGap card ss caps)
    (fun i r => r.Small B ∧ r.index.size = count (s i) (networkDepth (s i))) ?_ ?_
  · let r : {i // p i} → I := Subtype.val
    exact (h.pull r (WordTime.self _)).compactOrder (fun i => card (r i))
      linear num (ss.reindex r) (caps.reindex r) (fun i => hs (r i))
      (fun i => (bounds (r i)).1) (fun i => (bounds (r i)).2.1) (fun i => i.property)
  · let r : {i // ¬p i} → I := Subtype.val
    let sz : {i // ¬p i} → CircuitSize := fun i => ⟨s (r i), hs _⟩
    have room := fun i : {i // ¬p i} => (bounds (r i)).2.2.resolve_left
      (show ¬ 2^40 * s (r i) * m (r i) ≤ 4^m (r i) - cap (r i) by
        rw [← card]
        exact i.property)
    exact u.directTrace (s := sz) linear (h.pull r (WordTime.self _))
      (fun i => card (r i)) num (ss.reindex r) (caps.reindex r)
      (fun i => (room i).1) (fun i => (room i).2.1)
      (fun i => by rw [card]; exact (room i).2.2)

theorem familyCount_real (s : CircuitSize) :
    (s.val : ℝ) * Real.logb 2 s.val ≤ familyCount s ∧
      (familyCount s : ℝ) ≤ 418 * s.val * Real.logb 2 s.val := by
  have hb : (1 : ℝ) < 2 := by norm_num
  have hp : (0 : ℝ) < 2 := by norm_num
  have hs : (2 : ℝ) ≤ s.val := by exact_mod_cast s.property
  have hfloor : (2 : ℝ) ^ Nat.log 2 s.val ≤ s.val := by
    exact_mod_cast Nat.pow_log_le_self 2 (by have := s.property; omega : s.val ≠ 0)
  have hceil : (s.val : ℝ) ≤ (2 : ℝ) ^ (Nat.log 2 s.val + 1) := by
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) s.val).le
  have hlo := Real.logb_le_logb_of_le hb (pow_pos hp _) hfloor
  have hhi := Real.logb_le_logb_of_le hb (hp.trans_le hs) hceil
  rw [Real.logb_pow hp, Real.logb_self_eq_one hb, mul_one] at hlo hhi
  have hlog1 : 1 ≤ Real.logb 2 (s.val : ℝ) := by
    simpa only [Real.logb_self_eq_one hb] using Real.logb_le_logb_of_le hb hp hs
  have hcount2 : (Nat.log 2 s.val : ℝ) + 1 ≤ 2 * Real.logb 2 s.val := by
    linarith only [hlo, hlog1]
  push_cast at hhi
  constructor
  · calc
      _ ≤ (s.val : ℝ) * ((Nat.log 2 s.val : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left hhi (by positivity)
      _ ≤ _ := by exact_mod_cast familyCount_lower s
  · calc
      (familyCount s : ℝ) ≤ 209 * ((s.val : ℝ) * ((Nat.log 2 s.val : ℝ) + 1)) := by
        exact_mod_cast familyCount_upper s
      _ ≤ 209 * ((s.val : ℝ) * (2 * Real.logb 2 s.val)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcount2 (by positivity)) (by norm_num)
      _ = _ := by ring

universe u

/-- The compact universal construction of Theorem 3, with real hypotheses,
one time bound across the two gap regimes, and the same exact switch count
in each regime. The supplied family is independent of every field and input. -/
theorem Family.construction (u : Family) :
    ∃ C B : ℕ, 0 < C ∧
    ∀ {I : Type u} {A : Type} [Fintype A] {x : I → List A}
      {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
      {k : ∀ i, Numbering (K i)} {m s cap : I → ℕ},
      FieldTime x k → ∀ (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit),
      WordTime x (fun i => marks (s i)) → WordTime x (fun i => marks (cap i)) →
      (∀ i, 2 ≤ s i) →
      (∀ i, (C : ℝ) * s i ≤ min (cap i : ℝ) (Real.sqrt (Fintype.card (K i)))) →
      (∀ i, (C : ℝ) * s i * Real.logb 2 (s i) ≤ (Fintype.card (K i) : ℝ) - cap i) →
      letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
      letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
      ∃ r : ∀ i, TraceSolution (K i) (s i) (cap i), TraceOrder x k num r ∧
        ∀ i, (r i).Small B ∧ (r i).index.size = count (s i) (networkDepth (s i)) ∧
          (s i : ℝ) * Real.logb 2 (s i) ≤ (r i).index.size ∧
          ((r i).index.size : ℝ) ≤ 418 * s i * Real.logb 2 (s i) := by
  obtain ⟨B, linear⟩ := Compact.linear
  refine ⟨2 * u.traceConstant, B, by unfold Family.traceConstant; positivity, ?_⟩
  intro I A _ x K _ _ k m s cap h card num ss caps hs wide gap
  letI : ∀ i, CharP (K i) 2 := fun i => binary_char_of_order (card i)
  letI : ∀ i, Algebra Bit (K i) := fun i => ZMod.algebra _ _
  have bound := fun i => trace_real_params (hs i) (card i) (wide i) (gap i)
  obtain ⟨r, time, ok⟩ := u.traceRange linear h card num ss caps hs
    (fun i => (bound i).1) (fun i => (bound i).2.1) (fun i => (bound i).2.2)
  refine ⟨r, time, fun i => ⟨(ok i).1, (ok i).2, ?_⟩⟩
  let sz : CircuitSize := ⟨s i, hs i⟩
  rw [(ok i).2, ← familyCount_eq sz]
  exact familyCount_real sz

end Andreev.Bit.Compact

#print axioms Andreev.Bit.Compact.Family.traceRange
#print axioms Andreev.Bit.Compact.familyCount_real
#print axioms Andreev.Bit.Compact.Family.construction
