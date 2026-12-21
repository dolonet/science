import TwoCoordinates
import PowerCoordinates

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K F : I → Type} [∀ i, Field (F i)]
  {h : I → ℕ} {e : ∀ i, K i → Fin (h i) → F i}
  {z : ∀ i, Numbering (K i)} {f : ∀ i, Numbering (F i)}

/-- Evaluate two linear forms, each encoded by a field element. -/
def twoForms {L R : Type} [Field R] {n : ℕ} (a : L → Fin n → R)
    (u : L × L) (v : L) (j : Fin 2) : R :=
  ∑ r, a (if j = 0 then u.1 else u.2) r * a v r

theorem MatrixTime.twoForms (coord : MatrixTime x z (fun i => Numbering.fin (h i)) f e)
    (field : FieldTime x f) (sz : SizeTime x z)
    (dim : WordTime x (fun i => marks (h i))) :
    MatrixTime x (fun i => (z i).prod (z i)) z (fun i => (f i).two)
      (fun i => Andreev.Bit.twoForms (e i)) := by
  refine MatrixTime.build _ (sz.prod sz) sz field.size.two ?_
  intro J B _ w s u v env hu hv
  have fld := field.pull s env
  have n := (SizeTime.fin dim).pull s env
  have tab := coord.pull s env
  have a := tab.row n fld.size (hu.fst (sz.pull s env))
  have b := tab.row n fld.size (hu.snd (sz.pull s env))
  have arg := tab.row n fld.size hv
  exact ValueTime.two fld.size (fld.dot n a arg) (fld.dot n b arg)

theorem MatrixTime.precomposeRows {D : I → Type} {d : ∀ i, Numbering (D i)}
    {C : I → Type} {c : ∀ i, Numbering (C i)} {M : ∀ i, Matrix (C i) (K i) (D i)}
    (time : MatrixTime x c z d M) {g : ∀ i, K i → K i}
    (rows : SizeTime x c) (cols : SizeTime x z) (out : SizeTime x d)
    (before : MapTime x z z g) :
    MatrixTime x c z d (fun i r v => M i r (g i v)) := by
  refine MatrixTime.build _ rows cols out ?_
  intro J B _ y s u v env hu hv
  have n := cols.pull s env
  exact (time.pull s env).apply n (out.pull s env) hu ((before.pull s env).apply n hv)

#print axioms twoForms
#print axioms MatrixTime.twoForms
#print axioms MatrixTime.precomposeRows

end Andreev.Bit
