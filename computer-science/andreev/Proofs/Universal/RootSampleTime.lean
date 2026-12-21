import TraceControls
import FieldArithmetic
import AllMonomials
import InverseNumber

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {k : ∀ i, Numbering (K i)}

open DG29.TraceControls

theorem FieldTime.squareRoot [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
    [∀ i, Algebra (ZMod 2) (K i)] (h : FieldTime x k)
    {v : ∀ i, K i} (hv : ValueTime x k v) :
    ValueTime x k (fun i => squareRoot (v i)) := by
  have test : TestTime x k (fun i (w : K i) => w ^ 2 = v i) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s w env hw
    simpa only [pow_two] using ((h.pull s env).mul hw hw).eq (hv.pull s env)
  refine test.unique h.size ?_
  intro i w
  constructor
  · intro hw
    rw [← hw, squareRoot_sq]
  · rintro rfl
    exact sq_squareRoot (v i)

theorem FieldTime.sampleMono [∀ i, Algebra (ZMod 2) (K i)] (h : FieldTime x k)
    {v : ∀ i, K i} (hv : ValueTime x k v) {n : I → ℕ} {a : ∀ i, Fin (n i)}
    (ha : WordTime x (fun i => marks (a i).val)) {c : ∀ i, K i}
    (hc : ValueTime x k c) :
    ValueTime x k (fun i => sample (n i) (v i) (Andreev.Two.allMono (K i) (n i) (a i, c i))) := by
  simpa only [sample_apply, Andreev.Two.allMono_eval] using h.mul hc (h.pow hv ha)

theorem FieldTime.rootSampleMono [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
    [∀ i, Algebra (ZMod 2) (K i)] (h : FieldTime x k)
    {v : ∀ i, K i} (hv : ValueTime x k v) {n : I → ℕ} {a : ∀ i, Fin (n i)}
    (ha : WordTime x (fun i => marks (a i).val)) {c : ∀ i, K i}
    (hc : ValueTime x k c) :
    ValueTime x k
      (fun i => rootSample (n i) (v i) (Andreev.Two.allMono (K i) (n i) (a i, c i))) := by
  simpa only [rootSample_apply, sample_apply] using h.squareRoot (h.sampleMono hv ha hc)

#print axioms Andreev.Bit.FieldTime.squareRoot
#print axioms Andreev.Bit.FieldTime.sampleMono
#print axioms Andreev.Bit.FieldTime.rootSampleMono

end Andreev.Bit
