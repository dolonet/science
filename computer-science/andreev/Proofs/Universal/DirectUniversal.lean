import TraceCompiler
import UniversalBounds
import GivenDirect

namespace Andreev.Bit

open DG29.TraceControls Andreev.Network Andreev.Unroll

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {m cap : I → ℕ} {s : I → CircuitSize}

/-- Program the universal circuit through its private prefix when the
larger site layout fits in each of the three budgets. -/
theorem UniversalFamily.directTrace (u : UniversalFamily) (h : FieldTime x k)
    (card : ∀ i, Fintype.card (K i) = 4 ^ m i) (num : Numbering Bit)
    (ss : WordTime x (fun i => sizeWord (s i))) (caps : WordTime x (fun i => marks (cap i)))
    (wide : ∀ i, universalGap u * ((s i).val * (Nat.log 2 (s i).val + 1)) ≤ 2^m i)
    (low : ∀ i, universalGap u * ((s i).val * (Nat.log 2 (s i).val + 1)) ≤ cap i)
    (high : ∀ i, universalGap u * ((s i).val * (Nat.log 2 (s i).val + 1)) ≤
      Fintype.card (K i) - cap i) :
    ∃ r : ∀ i, TraceSolution (K i) (s i).val (cap i), TraceOrder x k num r ∧
      ∀ i, (r i).Small u.linear ∧ (r i).index.size = programCount (s i) := by
  have large := fun i => universalGap_le u (s i)
  obtain ⟨tbl, order⟩ := h.directOrder (C := fun i => u.circuit (s i)) card num
    (ss.trans (u.gateCount.reindex s)) caps (ss.trans (programCount_time.reindex s)) ss
    (ss.trans (u.build.reindex s)) (fun _ => le_rfl) (fun i => universalSize_ge u (s i))
    (fun i => (large i).trans (wide i)) (fun i => (large i).trans (low i))
    (fun i => (large i).trans (high i))
  let r (i : I) : TraceSolution (K i) (s i).val (cap i) :=
    { W := Fin (programCount (s i))
      index := Numbering.fin _
      accepts := fun p v => (u.circuit (s i)).accepted (Fin.append (readPins p) v)
      table := tbl i
      compile := fun C hg => traceCode (s i) C hg
      correct := fun C hg hn v => traceCode_correct u (s i) C hg hn v }
  refine ⟨r,⟨order.listing, ?_, order.encode, order.decode⟩,?_⟩
  · intro J B _ y a n g C hg env circ
    exact traceCode_time (s := fun j => s (a j)) num (env.trans (ss.reindex a)) circ hg
  · exact fun i => ⟨fun p => u.fixed (s i) (readPins p),rfl⟩

#print axioms UniversalFamily.directTrace

end Andreev.Bit
