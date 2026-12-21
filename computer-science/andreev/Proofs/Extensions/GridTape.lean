import GridInverse
import GridOutput

namespace Andreev.Bit

open DG285.Plane Andreev.Lines Andreev.Projection Polynomial

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)}
  {t : ∀ i, Tower (F i) (K i)} {s k : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
  {g : ∀ i, KeptGrid (t i) (u i) (k i)}

/-- Recover the padded polynomial tape from the two component value tables. -/
theorem GridTime.tape (h : GridTime x f z g)
    {p : ∀ i, BoundedPolynomial (K i) (k i)} {U V : ∀ i, Polynomial (K i)}
    (below : ∀ i, k i < Fintype.card (K i))
    (eq : ∀ i, (p i).val = rootProduct (g i).Z * (U i + C (t i).γ * V i))
    (hv : MapTime x z z (fun i a => (U i).eval a))
    (hw : MapTime x z z (fun i a => (V i).eval a)) :
    WordTime x (fun i => bitTape (z i).elem (p i)) := by
  have field := h.tower.field
  have addresses : MapTime x z z (fun _ a => a) :=
    MapTime.build _ field.size field.size (fun _ _ _ _ _ _ _ arg => arg)
  refine field.recoverTape field.size h.cap addresses (fun _ => fun _ _ e => e) below ?_
  refine MapTime.build _ field.size field.size ?_
  intro J B _ y r a env arg
  have tower := h.tower.pull r env
  have fld := tower.field
  have root := ((field.rootValues h.zero).pull r env).apply fld.size arg
  have left := (hv.pull r env).apply fld.size arg
  have right := (hw.pull r env).apply fld.size arg
  refine (fld.mul root (fld.add left (fld.mul tower.gamma right))).congr (fun _ => rfl) ?_
  intro j
  simp only [eq (r j), eval_mul, eval_add, eval_C]

#print axioms Andreev.Bit.GridTime.tape

end Andreev.Bit
