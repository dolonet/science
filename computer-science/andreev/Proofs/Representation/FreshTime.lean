import FreshColumn

namespace Andreev.Bit

open Matrix

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K B : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}
  {den : ∀ i, C i → B i} {p : ∀ i, C i → Prop}

theorem MatrixTime.fresh [∀ i, Fintype (R i)] [∀ i, Fintype (C i)] [∀ i, Field (K i)]
    (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    (same : TestTime x (fun i => (f i).prod (f i)) (fun i a => den i a.1 = den i a.2))
    (selected : TestTime x f p) :
    TestTime x f (fun i => freshColumn (K i) (den i) (fun c r => M i r c) (p i)) := by
  refine TestTime.build _ cols ?_
  intro J E _ y s c env hc
  have rows' := rows.pull s env
  have cols' := cols.pull s env
  have field' := field.pull s env
  have h' := h.pull s env
  have selected' := selected.pull s env
  have count := selected'.sizeSubtype cols'
  letI : ∀ j : J, Fintype {d : C (s j) // p (s j) d} :=
    fun j => Fintype.ofEquiv _ ((f (s j)).subtype (p (s j))).elem
  have keyTest : TestTime y (fun j => (f (s j)).subtype (p (s j)))
      (fun j d => den (s j) d.val = den (s j) (c j)) := by
    refine TestTime.build _ count ?_
    intro L D _ z t d env' hd
    have cols'' := cols'.pull t env'
    have original := (selected'.pull t env').subtypeVal cols'' hd
    exact ((same.pull s env).pull t env').apply (original.pair (hc.pull t env') cols'')
  have used : WordTime y (fun j => [truthBit (∃ d, p (s j) d ∧ den (s j) d = den (s j) (c j))]) := by
    refine (keyTest.any count).congr (fun _ => rfl) ?_
    intro j
    apply congrArg (fun q => [truthBit q])
    apply propext
    exact ⟨fun ⟨d, hd⟩ => ⟨d.val, d.property, hd⟩, fun ⟨d, hp, hd⟩ => ⟨⟨d, hp⟩, hd⟩⟩
  have restricted := h'.restrictCols rows' cols' field'.size selected'
  have dependent := restricted.memSpan rows' count field' (h'.col rows' cols' field'.size hc)
  exact used.truthNot.truthAnd dependent.truthNot

#print axioms MatrixTime.fresh

end Andreev.Bit
