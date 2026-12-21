import GridMatrix
import RecoverCoeffs

namespace Andreev.Bit

open Andreev.Network Andreev.Projection

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {z : ∀ i, Numbering (K i)} {n k : I → ℕ}
  {acc : ∀ i, (Fin (n i) → Bool) → Prop} {a : ∀ i, ReadableTable (K i) (k i) (acc i)}

theorem GridOutputTime.inverse (h : GridOutputTime x z a) (field : FieldTime x z)
    (count : WordTime x (fun i => marks (n i))) (cap : WordTime x (fun i => marks (k i)))
    (p : ∀ i, {w : BoundedPolynomial (K i) (k i) // ∀ u, (a i).matrix u (w.val.eval u) = true})
    (tape : WordTime x (fun i => bitTape (z i).elem (p i).val)) :
    WordTime x (fun i => List.ofFn ((a i).equiv (p i)).val) := by
  let val (i : I) := (p i).val.val
  have values := field.evaluateRows (P := fun i => (p i).val) (SizeTime.fin count) cap h.addr tape
  have read : TestTime x (fun i => Numbering.fin (n i))
      (fun i j => (val i).eval ((a i).address j) ∈ (a i).symbols j true) := by
    refine TestTime.build _ (SizeTime.fin count) ?_
    intro J B _ y r v env arg
    have size := field.size.pull r env
    exact ((h.labels true).pull r env).apply (arg.pair ((values.pull r env).apply size arg) size)
  refine WordTime.congr read (fun _ => rfl) ?_
  intro i
  apply congrArg List.ofFn
  funext j
  change truthBit ((val i).eval ((a i).address j) ∈ (a i).symbols j true) =
    ((a i).equiv (p i)).val j
  have good := (a i).reads (p i) j
  rw [Bool.eq_iff_iff, truthBit_iff]
  cases e : ((a i).equiv (p i)).val j <;> rw [e] at good
  · exact ⟨fun hm => (Finset.disjoint_left.mp ((a i).disjoint j) good hm).elim,
      fun he => (Bool.false_ne_true he).elim⟩
  · exact ⟨fun _ => rfl, fun _ => good⟩

#print axioms GridOutputTime.inverse

end Andreev.Bit
