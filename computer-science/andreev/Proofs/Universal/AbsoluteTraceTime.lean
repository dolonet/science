import TraceControls
import FieldArithmetic

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {k : ∀ i, Numbering (K i)}

private theorem FieldTime.frobeniusPowers (h : FieldTime x k) {r : I → ℕ}
    (hr : WordTime x (fun i => marks (r i))) {v : ∀ i, K i}
    (hv : ValueTime x k v) :
    ValueTime x k (fun i => v i ^ (2 ^ r i)) := by
  refine ValueTime.fold h.size hr (fun i j => v i ^ (2 ^ j))
    (hv.congr (fun _ => rfl) (fun i => by simp)) ?_
  intro J B _ y s j env _ acc
  refine ((h.pull s env).mul acc acc).congr (fun _ => rfl) ?_
  intro t
  apply congrArg (fun a => marks ((k (s t)).rank a).val)
  change v (s t) ^ (2 ^ (j t).val) * v (s t) ^ (2 ^ (j t).val) =
    v (s t) ^ (2 ^ ((j t).val + 1))
  rw [pow_succ 2, pow_mul, pow_two]

variable [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra (ZMod 2) (K i)]

/-- Compute the absolute trace by summing iterated squares and testing for zero. -/
theorem FieldTime.bitTrace (h : FieldTime x k) {d : I → ℕ}
    (size : ∀ i, Fintype.card (K i) = 2 ^ d i)
    (hd : WordTime x (fun i => marks (d i)))
    (num : Numbering DG29.TraceControls.Bit) {v : ∀ i, K i}
    (hv : ValueTime x k v) :
    ValueTime x (fun _ => num) (fun i => DG29.TraceControls.bitTrace (size i) (v i)) := by
  have sum := h.sumFin hd (fun i j => v i ^ (2 ^ j.val)) (by
    intro J B _ y s j env idx
    exact (h.pull s env).frobeniusPowers idx (hv.pull s env))
  have trace : ValueTime x k (fun i => DG29.TraceKernel.traceValue (d i) (v i)) := by
    refine sum.congr (fun _ => rfl) ?_
    intro i
    apply congrArg (fun a => marks ((k i).rank a).val)
    exact Fin.sum_univ_eq_sum_range (fun j => v i ^ (2 ^ j)) (d i)
  have zero : ValueTime x (fun _ => num) (fun _ => 0) :=
    WordTime.fixed x (marks (num.rank 0).val)
  have one : ValueTime x (fun _ => num) (fun _ => 1) :=
    WordTime.fixed x (marks (num.rank 1).val)
  refine (ValueTime.cond (trace.eq h.zero) zero one).congr (fun _ => rfl) ?_
  intro i
  have binary : ∀ b : DG29.TraceControls.Bit, b = 0 ∨ b = 1 := by decide
  have eqZero := DG29.TraceControls.bitTrace_eq_zero (size i) (v i)
  dsimp only
  by_cases hz : DG29.TraceKernel.traceValue (d i) (v i) = 0
  · rw [if_pos ((truthBit_iff _).mpr hz), eqZero.mpr hz]
  · have ho := (binary (DG29.TraceControls.bitTrace (size i) (v i))).resolve_left
      (fun he => hz (eqZero.mp he))
    rw [if_neg (fun ht => hz ((truthBit_iff _).mp ht)), ho]

end Andreev.Bit

#print axioms Andreev.Bit.FieldTime.bitTrace
