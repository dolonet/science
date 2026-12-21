import TraceListing
import TapeBelow
import EvalBelow

namespace Andreev.Bit

open DG29.TraceControls Andreev.Projection

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K W : I → Type} [∀ i, Field (K i)] [∀ i, Algebra Bit (K i)]
  {s cap : I → ℕ} {U : ∀ i, (W i → Bit) → (Fin (s i) → Bool) → Prop}
  {k : ∀ i, Numbering (K i)} {w : ∀ i, Numbering (W i)} {num : Numbering Bit}
  {t : ∀ i, TraceTable (K i) (W i) (s i) (cap i) (U i)}

/-- Read each input bit by evaluating the witness at its data address. -/
theorem TraceListing.decode (h : TraceListing x k w num t) (ops : FieldTime x k)
    (ns : WordTime x (fun i => marks (s i))) (caps : WordTime x (fun i => marks (cap i)))
    {u : ∀ i, W i → Bit}
    (V : ∀ i, {P : BoundedPolynomial (K i) (cap i) // ∀ r, P.val.eval r ∈ (t i).rows (u i) r})
    (tape : WordTime x (fun i => bitTape (k i).elem (V i).val)) :
    TestTime x (fun i => Numbering.fin (s i)) (fun i j => ((t i).equiv (u i) (V i)).val j = true) := by
  let P (i : I) := (belowEquiv (K i) (cap i + 1) (cap i) rfl).symm (V i).val
  have coeffs := (tapeBelow (x := x) (f := k) (fun _ => rfl) P).mp (by simpa only
    [P, Equiv.apply_symm_apply] using tape)
  have counts := caps.add (WordTime.fixed x (marks 1))
  refine TestTime.build _ ns ?_
  intro J B _ y r a env idx
  have field := ops.pull r env
  have address := (h.address.pull r env).apply field.size idx
  have label := ((h.label true).pull r env).apply field.size idx
  have value := field.evalBelow (env.trans (counts.reindex r)) (U := fun j => P (r j))
    (coeffs.pull r env) address
  refine (value.eq label).congr (fun _ => rfl) ?_
  intro j
  apply congrArg (fun b => [b])
  apply Bool.eq_iff_iff.mpr
  rw [truthBit_iff, truthBit_iff]
  change (V (r j)).val.val.eval ((t (r j)).address (a j)) = (t (r j)).label (a j) true ↔ _
  rw [(t (r j)).reads (u (r j)) (V (r j)) (a j)]
  exact ⟨fun eq => (t (r j)).distinct (a j) eq, congrArg ((t (r j)).label (a j))⟩

#print axioms Andreev.Bit.TraceListing.decode

end Andreev.Bit
