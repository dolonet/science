import OddLabel
import OddClock
import DirectLabelTime

namespace Andreev.OddPack

open Andreev.Bit DG29.TraceControls

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K Y : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)} {z : ∀ i, Numbering (Y i)}
  {s d n : I → ℕ} {T Z : ∀ i, Finset (K i)}
  {S : ∀ i, RowSystem (F i) (K i) (Place (s i) (d i)) (Y i)
    (Fin (s i)) (PackSite (d i)) (T i)}

private theorem input_place {j : ∀ i, Fin (n i)}
    (hj : ValueTime x (fun i => Numbering.fin (n i)) j) (hn : ∀ i, n i ≤ s i) :
    ValueTime x (fun i => places (s i) (d i)) (fun i => .inl (Fin.castLE (hn i) (j i))) := by
  have slot : ValueTime x (fun i => Numbering.fin (s i))
      (fun i => Fin.castLE (hn i) (j i)) := hj
  exact slot.inl

theorem label_time [∀ i, Fintype (K i)]
    (rows : RowTime x (fun i => places (s i) (d i)) z f k S)
    (base : FieldTime x f) (ops : FieldTime x k)
    (zeros : TestTime x k (fun i a => a ∈ Z i)) (ns : WordTime x (fun i => marks (n i)))
    (hn : ∀ i, n i ≤ s i) (b : Bool) :
    MapTime x (fun i => Numbering.fin (n i)) k (fun i j => label (S i) (hn i) (Z i) j b) := by
  have identity : MapTime x k k (fun i => Equiv.refl (K i)) := by
    refine MapTime.build _ ops.size ops.size ?_
    intro J B _ y r a _ ha
    exact ha
  have bit : ValueTime x f (fun i => (b.toNat : F i)) := by
    cases b
    · simpa [Bool.toNat] using base.zero
    · simpa [Bool.toNat] using base.one
  refine MapTime.build _ (SizeTime.fin ns) ops.size ?_
  intro J B _ y r j env hj
  exact (rows.pull r env).dataSymbol (base.pull r env) (ops.pull r env)
    (zeros.pull r env) (fun _ => Equiv.refl _) (identity.pull r env)
    (fun i t => (t.toNat : F (r i))) b (bit.pull r env) (input_place hj fun i => hn (r i))

theorem address_time
    (rows : RowTime x (fun i => places (s i) (d i)) z f k S)
    (ks : SizeTime x k) (ns : WordTime x (fun i => marks (n i))) (hn : ∀ i, n i ≤ s i) :
    MapTime x (fun i => Numbering.fin (n i)) k (fun i j => dataAddress (S i) (hn i) j) := by
  refine MapTime.build _ (SizeTime.fin ns) ks ?_
  intro J B _ y r j env hj
  exact ((rows.siteAddress ks).pull r env).apply (ks.pull r env)
    (input_place hj fun i => hn (r i))

end Andreev.OddPack

#print axioms Andreev.OddPack.label_time
#print axioms Andreev.OddPack.address_time
