import FamilyCompactCompiler
import GivenDirect

namespace Andreev.Bit.Compact

open DG29.TraceControls Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {m cap : I → ℕ} {s : I → CircuitSize} {B : ℕ}

def Family.directGap (u : Family) : ℕ := 2^40 * (u.factor + 1)

theorem Family.directGap_pos (u : Family) : 1 ≤ u.directGap := by
  show 0 < u.directGap
  unfold Family.directGap
  positivity

theorem Family.directGap_le (u : Family) (s : CircuitSize) :
    2^40 * u.gates s ≤ u.directGap * (s.val * (Nat.log 2 s.val + 1)) := by
  unfold Family.directGap
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  exact (u.size s).trans (Nat.mul_le_mul_right _ (Nat.le_succ u.factor))

/-- When all three budgets can pay for the whole universal circuit, realize
it as a fixed circuit with exactly the compact tap inputs as private switches. -/
theorem Family.directTrace (u : Family) (linear : Linear B) (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit)
    (ss : WordTime x (fun i => sizeWord (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (wide : ∀ i, u.directGap * ((s i).val * (Nat.log 2 (s i).val + 1)) ≤ 2^m i)
    (low : ∀ i, u.directGap * ((s i).val * (Nat.log 2 (s i).val + 1)) ≤ cap i)
    (high : ∀ i, u.directGap * ((s i).val * (Nat.log 2 (s i).val + 1)) ≤
      Fintype.card (K i) - cap i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i).val (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small B ∧ (r i).index.size = count (s i).val (networkDepth (s i).val) := by
  have large := fun i => u.directGap_le (s i)
  obtain ⟨tbl, order⟩ := h.directOrder (C := fun i => u.circuit (s i)) card num
    (ss.trans (u.gateCount.reindex s)) caps (ss.trans (familyCount_time.reindex s)) ss
    (ss.trans (u.build.reindex s)) (fun _ => le_rfl) (fun i => (s i).property.trans (u.lower (s i)))
    (fun i => (large i).trans (wide i)) (fun i => (large i).trans (low i))
    (fun i => (large i).trans (high i))
  let r (i : I) : TraceSolution (K i) (s i).val (cap i) :=
    { W := Fin (familyCount (s i))
      index := Numbering.fin _
      accepts := fun p v => (u.circuit (s i)).accepted (Fin.append (readPins p) v)
      table := tbl i
      compile := fun C hg => familyCode (s i) C hg
      correct := fun C hg hn v => u.code_correct (s i) C hg hn v }
  refine ⟨r, ⟨order.listing, ?_, order.encode, order.decode⟩, ?_⟩
  · intro J B _ y a n g C hg env circ
    exact familyCode_time (s := fun j => s (a j)) num (env.trans (ss.reindex a)) circ hg
  · exact fun i => ⟨fun p => u.fixed linear (s i) (readPins p), familyCount_eq (s i)⟩

end Andreev.Bit.Compact

#print axioms Andreev.Bit.Compact.Family.directGap_pos
#print axioms Andreev.Bit.Compact.Family.directGap_le
#print axioms Andreev.Bit.Compact.Family.directTrace
