import PrefixBasis
import MatrixTime
import SolveTime

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}

theorem MatrixTime.restrictCols (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (sz : SizeTime x k)
    {p : ∀ i, C i → Prop} (test : TestTime x f p) :
    MatrixTime x e (fun i => (f i).subtype (p i)) k
      (fun i => Matrix.of fun r c => M i r c.val) := by
  refine MatrixTime.build _ rows (test.sizeSubtype cols) sz ?_
  intro J B _ y s r c env hr hc
  have cols' := cols.pull s env
  exact (h.pull s env).apply cols' (sz.pull s env) hr
    ((test.pull s env).subtypeVal cols' hc)

variable [∀ i, Fintype (R i)] [∀ i, Fintype (C i)] [∀ i, Field (K i)]

theorem MatrixTime.leading (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k) :
    TestTime x f (fun i => leadingCol (f i) (fun c r => M i r c)) := by
  refine TestTime.build _ cols ?_
  intro J B _ y s c env hc
  let p (j : J) (d : C (s j)) : Prop := ((f (s j)).rank d).val < ((f (s j)).rank (c j)).val
  have rows' := rows.pull s env
  have cols' := cols.pull s env
  have field' := field.pull s env
  have h' := h.pull s env
  have test : TestTime y (fun j => f (s j)) p := by
    refine TestTime.build _ cols' ?_
    intro L E _ z t d env' hd
    exact (WordTime.lt hd (hc.pull t env')).ofDecide
  letI : ∀ j : J, Fintype {d : C (s j) // p j d} :=
    fun j => Fintype.ofEquiv _ ((f (s j)).subtype (p j)).elem
  have restricted := h'.restrictCols rows' cols' field'.size test
  have hit := restricted.memSpan rows' (test.sizeSubtype cols') field'
    (h'.col rows' cols' field'.size hc)
  refine hit.truthNot.congr (fun _ => rfl) ?_
  intro j
  have hrange :
      Set.range (fun d : {d : C (s j) // p j d} => fun r => M (s j) r d.val) =
        (fun d r => M (s j) r d) '' {d | p j d} := by
    ext b
    constructor
    · rintro ⟨d, rfl⟩
      exact ⟨d.val, d.property, rfl⟩
    · rintro ⟨d, hd, rfl⟩
      exact ⟨⟨d, hd⟩, rfl⟩
  change [truthBit ((fun r => M (s j) r (c j)) ∉ Submodule.span (K (s j))
    (Set.range (fun d : {d : C (s j) // p j d} => fun r => M (s j) r d.val)))] = _
  rw [hrange]
  rfl

#print axioms MatrixTime.restrictCols
#print axioms MatrixTime.leading

end Andreev.Bit
