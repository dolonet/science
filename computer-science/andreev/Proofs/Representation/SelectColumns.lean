import LeadingTime

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]

/-- Select a basis of the column span and return its original column numbers. -/
theorem MatrixTime.selectColumns (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k) :
    ∃ (n : I → ℕ) (ix : ∀ i, Fin (n i) → C i),
      WordTime x (fun i => marks (n i)) ∧
      MapTime x (fun i => Numbering.fin (n i)) f ix ∧
      (∀ i, LinearIndependent (K i) (fun j r => M i r (ix i j))) ∧
      ∀ i, Submodule.span (K i) (Set.range (fun j r => M i r (ix i j))) =
        Submodule.span (K i) (Set.range (fun c r => M i r c)) := by
  let p (i : I) := leadingCol (f i) (fun c r => M i r c)
  let basisNum (i : I) := (f i).subtype (p i)
  have test : TestTime x f p := h.leading rows cols field
  have count : SizeTime x basisNum := test.sizeSubtype cols
  refine ⟨fun i => (basisNum i).size, fun i j => ((basisNum i).elem j).val, count, ?_, ?_, ?_⟩
  · refine MapTime.build _ count cols ?_
    intro J B _ y s j env hj
    have ranked : ValueTime y (fun l => basisNum (s l)) (fun l => (basisNum (s l)).elem (j l)) := by
      refine hj.congr (fun _ => rfl) ?_
      intro l
      simp [Numbering.rank, Numbering.fin]
    exact (test.pull s env).subtypeVal (cols.pull s env) ranked
  · intro i
    exact (leadingCol_linearIndependent (f i) (fun c r => M i r c)).comp
      (basisNum i).elem (basisNum i).elem.injective
  · intro i
    have hrange :
        Set.range (fun j r => M i r (((basisNum i).elem j).val)) =
          Set.range (fun c : {c // p i c} => fun r => M i r c.val) :=
      (basisNum i).elem.surjective.range_comp (fun c : {c // p i c} => fun r => M i r c.val)
    rw [hrange]
    exact leadingCol_span (f i) (fun c r => M i r c)

#print axioms MatrixTime.selectColumns

end Andreev.Bit
