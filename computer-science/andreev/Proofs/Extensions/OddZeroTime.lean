import OddClock
import OddTransfer
import SelectZeros
import AddressSetTime
import WordMultiply

namespace Andreev.OddPack

open Andreev.Bit DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s d r : I → ℕ}

theorem span_time (l : LayoutTime x s d) :
    WordTime x (fun i => marks (spanSize (s i) (d i))) :=
  (WordTime.fixed x (marks 2070)).mul
    (l.bound.add ((WordTime.fixed x (marks 192)).mul l.blocks))

variable {F K Y : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {z : ∀ i, Numbering (Y i)}
  {T : ∀ i, Finset (K i)}
  {S : ∀ i, RowSystem (F i) (K i) (Place (s i) (d i)) (Y i) (Fin (s i))
    (PackSite (d i)) (T i)}

theorem span_zeros (l : LayoutTime x s d)
    (rows : RowTime x (fun i => places (s i) (d i)) z f k S) (ops : FieldTime x k)
    (cap : WordTime x (fun i => marks (r i)))
    (card : ∀ i, (T i).card = 2 * spanSize (s i) (d i))
    (low : ∀ i, spanSize (s i) (d i) ≤ r i + 1)
    (gap : ∀ i, r i + spanSize (s i) (d i) + 1 ≤ Fintype.card (K i)) :
    ∃ Z : ∀ i, Finset (K i), TestTime x k (fun i a => a ∈ Z i) ∧
      (∀ i, Disjoint (T i) (Z i)) ∧ ∀ i, (Z i).card + spanSize (s i) (d i) = r i + 1 := by
  refine (rows.addressSet ops.size).selectZeros ops.size cap (span_time l) low ?_
  intro i
  rw [card i]
  have hi := gap i
  omega

#print axioms Andreev.OddPack.span_time
#print axioms Andreev.OddPack.span_zeros

end Andreev.OddPack
