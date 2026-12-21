import AbsoluteTraceTime
import RootSampleTime
import NodalTime

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}

variable {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  [∀ i, CharP (K i) 2] [∀ i, Algebra Bit (K i)]
  {k : ∀ i, Numbering (K i)} {m : I → ℕ} {T : ∀ i, Finset (K i)}
  {z v : ∀ i, K i}

theorem FieldTime.symbolCheck (h : FieldTime x k)
    (size : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i))
    (ms : WordTime x (fun i => marks (m i))) (num : Numbering Bit)
    (ht : TestTime x k (fun i a => a ∈ T i))
    (hz : ValueTime x k z) (hv : ValueTime x k v) :
    ValueTime x (fun _ => num)
      (fun i => DG29.TraceControls.symbolCheck (size i) (T i) (z i) (v i)) := by
  have loc : ValueTime x k (fun i => (DG29.TraceKernel.locator (T i)).eval (z i)) := by
    simpa only [DG29.TraceKernel.locator, Polynomial.eval_prod, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, Andreev.Two.nodalValue] using h.nodalValue ht hz
  have sq := h.pow loc (n := fun _ => 2) (WordTime.fixed x (marks 2))
  exact h.bitTrace size ((WordTime.fixed x (marks 2)).mul ms) num (h.mul (h.inv sq) hv)

#print axioms FieldTime.symbolCheck

end Andreev.Bit
