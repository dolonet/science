import FieldArray
import RawClock

namespace Andreev.Bit

open DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F : I → Type} [∀ i, Field (F i)] [∀ i, Algebra Bit (F i)]
  {f : ∀ i, Numbering (F i)} {m s d : I → ℕ}
  {e : ∀ i, BitFrame (F i) (m i)} {r : ∀ i, SiteRecord (d i)}

theorem FieldTime.recordField (field : FieldTime x f)
    (alpha : ValueTime x f (fun i => (e i).alpha)) (layout : LayoutTime x s d)
    (table : MapTime x (fun i => signalNumber (d i)) (fun _ => Numbering.bool)
      (fun i q => r i q.1 q.2)) :
    ValueTime x f (fun i => (e i).recordField (r i)) := by
  simp only [BitFrame.recordField, BitFrame.put, Nat.zero_add]
  refine field.sumFin layout.signalSize (fun i j => BitFrame.recordDigits (r i) j •
    (e i).alpha ^ j.val) ?_
  intro J B _ y p j env idx
  have ops := field.pull p env
  have power := ops.pow (alpha.pull p env) idx
  have arg : ValueTime y (fun t => signalNumber (d (p t)))
      (fun t => (signalNumber (d (p t))).elem (j t)) :=
    idx.congr (fun _ => rfl) (fun _ => by simp [Numbering.rank])
  have bit := ((table.pull p env).apply (WordTime.fixed y (marks 2)) arg).toSymbol
  refine (ValueTime.cond bit power ops.zero).congr (fun _ => rfl) ?_
  intro t
  apply congrArg (fun z => marks ((f (p t)).rank z).val)
  unfold BitFrame.recordDigits
  cases h : r (p t) ((signalNumber (d (p t))).elem (j t)).1
      ((signalNumber (d (p t))).elem (j t)).2 <;>
    simp [h, show scalarBit false = 0 from rfl, show scalarBit true = 1 from rfl]

#print axioms Andreev.Bit.FieldTime.recordField

end Andreev.Bit
