import FreshColumn

namespace Andreev.Bit

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}

/-- Enumerate the passing columns by their indices in the filtered numbering. -/
theorem TestTime.enum {C : I → Type} {f : ∀ i, Numbering (C i)}
    {p : ∀ i, C i → Prop} (test : TestTime x f p) (cols : SizeTime x f) :
    MapTime x (fun i => Numbering.fin ((f i).subtype (p i)).size) f
      (fun i j => (((f i).subtype (p i)).elem j).val) := by
  refine MapTime.build _ (test.sizeSubtype cols) cols ?_
  intro J B _ y s j env hj
  have ranked : ValueTime y (fun l => (f (s l)).subtype (p (s l)))
      (fun l => ((f (s l)).subtype (p (s l))).elem (j l)) := by
    refine hj.congr (fun _ => rfl) ?_
    intro l
    simp [Numbering.rank, Numbering.fin]
  exact (test.pull s env).subtypeVal (cols.pull s env) ranked

variable {R C K : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
  {U : ∀ i, Submodule (K i) (R i → K i)}

/-- Compute the column rank as a unary word. -/
theorem MatrixTime.rankTime (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    (span : ∀ i, Submodule.span (K i) (Set.range (fun c r => M i r c)) = U i) :
    WordTime x (fun i => marks (FiniteDimensional.finrank (K i) (U i))) := by
  obtain ⟨n, ix, count, _, independent, basisSpan⟩ := h.selectColumns rows cols field
  refine count.congr (fun _ => rfl) ?_
  intro i
  have rank : FiniteDimensional.finrank (K i)
      (Submodule.span (K i) (Set.range (fun j r => M i r (ix i j)))) = n i := by
    simpa only [Fintype.card_fin] using finrank_span_eq_card (independent i)
  rw [basisSpan i, span i] at rank
  rw [rank]

#print axioms TestTime.enum
#print axioms MatrixTime.rankTime

end Andreev.Bit
