import DataLabel
import RowTime
import PadRows
import AddressSetTime
import InverseNumber

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X Y D R : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)}
  {T Z : ∀ i, Finset (K i)}
  {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}

/-- Recover the unique symbol matching the two readings, then apply padding. -/
theorem RowTime.dataSymbol (h : RowTime x e z f k S) (base : FieldTime x f)
    (ops : FieldTime x k) (zeros : TestTime x k (fun i a => a ∈ Z i))
    (op : ∀ i, K i ≃ K i) (ho : MapTime x k k (fun i => op i))
    (v : ∀ i, Bool → F i) (b : Bool) (hv : ValueTime x f (fun i => v i b))
    {a : ∀ i, X i} (ha : ValueTime x e a) :
    ValueTime x k (fun i => Andreev.Two.dataSymbol (S i) (op i) (a i) (v i) (Z i) b) := by
  let raw (i : I) := (op i).symm (((S i).readings (a i)).symm (v i b, 0))
  let target (i : I) : F i × F i := (v i b, 0)
  have ht : ValueTime x (fun i => (f i).prod (f i)) target := hv.pair base.zero base.size
  have test : TestTime x k
      (fun i c => (S i).readings (a i) (op i c) = target i) := by
    refine TestTime.build _ ops.size ?_
    intro J B _ y s c env hc
    have ks := ops.size.pull s env
    have read := (h.pull s env).sampleSite ks (base.size.pull s env)
      (ha.pull s env) ((ho.pull s env).apply ks hc)
    exact read.eq (ht.pull s env)
  have hr : ValueTime x k raw := by
    refine test.unique ops.size (fun i c => ?_)
    change (S i).readings (a i) (op i c) = target i ↔ c = raw i
    have hraw : (S i).readings (a i) (op i (raw i)) = target i := by
      simp [raw, target]
    rw [← hraw, ((S i).readings (a i)).injective.eq_iff, (op i).injective.eq_iff]
  have addr := (h.siteAddress ops.size).apply ops.size ha
  have factor := (ops.rootValues zeros).apply ops.size addr
  exact ops.mul factor hr

#print axioms Andreev.Bit.RowTime.dataSymbol

end Andreev.Bit
