import AnswerEquations
import FirstTarget
import ExtendValues
import ProgramShift
import ConstraintSamples
import SolvePolynomial
import SynthCoefficients

namespace Andreev.Bit

open Andreev.Two DG29.TraceControls

variable {I : Type*} {A : Type}
  {F K X Y D R B : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (K i)] [∀ i, CharP (K i) 2]
  [∀ i, Algebra Bit (F i)] [∀ i, Algebra Bit (K i)] [∀ i, IsScalarTower Bit (F i) (K i)]
  [∀ i, Fintype (F i)] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
  [∀ i, Fintype (D i)] [∀ i, Fintype (B i)]
  {T : ∀ i, Finset (K i)} {S : ∀ i, RowSystem (F i) (K i) (X i) (Y i) (D i) (R i) (T i)}
  {l m : I → ℕ} {a : ∀ i, F i ≃ₗ[Bit] (Fin (m i) → Bit)}
  {π : ∀ i, B i ↪ R i × Fin (m i)}
  {hk : ∀ i, Fintype.card (K i) = 2 ^ (2 * m i)}
  {M : ∀ i, (X i → F i) →ₗ[F i] (X i → F i)}

variable [Fintype A] {k : ∀ i, Numbering (K i)} {b : ∀ i, Numbering (B i)}
    {x : I → List A} {num : Numbering Bit}
    {c : ∀ i, ControlData (S i) (l i) (hk i) (M i) (a i) (π i)}

variable [∀ i, DecidableEq (K i)] {f : ∀ i, Numbering (F i)}
    {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (Y i)} {d : ∀ i, Numbering (D i)}

theorem ControlTime.answer (h : ControlTime x k b num c)
    (rows : RowTime x e z f k S) (fs : SizeTime x f) (ops : FieldTime x k)
    (ls : WordTime x (fun i => marks (l i))) (ms : WordTime x (fun i => marks (m i)))
    (ds : SizeTime x d)
    (bits : MatrixTime x f (fun i => Numbering.fin (m i)) (fun _ => num) (fun i v j => a i v j))
    (data : MapTime x d e (fun i j => (S i).site (.inl j)))
    {v : ∀ i, X i → F i} (hv : MapTime x e f v) {u : ∀ i, (c i).switches → Bit}
    (hu : MapTime x (fun i => switchNumber (k i) (c i).switches) (fun _ => num) u) :
    MapTime x (fun i => Numbering.fin (3 * l i)) k
      (fun i j => ((c i).answer (v i) (u i)).val.coeff j.val) := by
  classical
  letI : ∀ i, Fintype (c i).checks := fun i =>
    Fintype.ofEquiv _ (checkNumber (k i) (c i).checks).elem
  have ns : WordTime x (fun i => marks (3 * l i)) := (WordTime.fixed x (marks 3)).mul ls
  have field : FieldTime x (fun _ => num) := FieldTime.fixedField num
  have ps := SizeTime.fin ms
  have base := (rows.xs.prod ps).sum ((rows.ys.prod ps).sum (ds.prod ps))
  have cols := (SizeTime.fin ns).prod ops.size
  have sel := h.checkSize ops.size
  have raw := h.outside.sizeSubtype ops.size
  have small := rows.constraintsTable fs ops ns ms ds num bits data
  have all := rows.checksTable ops ns ms hk num
  have sub := (all.transpose raw cols field.size).restrictCols cols raw field.size h.checks
  obtain ⟨w,hw,eq⟩ := MatrixTime.solvePolynomial (fun i => (c i).equations) field
    (fun i => allMono_span (K i) (3 * l i))
    (base.sum sel) ops.size ns
    (MatrixTime.joinRows base sel cols field.size small (sub.transpose cols sel field.size))
    (b := fun i => (c i).target (v i) (u i))
    (MapTime.joinRows base sel field.size (MapTime.firstTarget rows.xs rows.ys ds fs ms num bits hv)
      (h.switches.zeroExtend sel field hu))
    (fun i => (c i).answer (v i) (u i)) (fun i => (c i).equations_iff (v i) (u i))
  simpa only [eq] using ops.synthCoefficients ns num hw

#print axioms ControlTime.answer

end Andreev.Bit
