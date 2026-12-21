import FreshSequence
import FreshFold

namespace Andreev.Bit

open FiniteDimensional

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {R C K B : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)} {M : ∀ i, Matrix (R i) (C i) (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
  {den : ∀ i, C i → B i} {U : ∀ i, Submodule (K i) (R i → K i)}

/-- Select a basis without reusing a key. The key type need not be finite.
The machine uses just the equality table on columns. -/
theorem MatrixTime.distinctColumns (h : MatrixTime x e f k M)
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    (same : TestTime x (fun i => (f i).prod (f i)) (fun i a => den i a.1 = den i a.2))
    (span : ∀ i, Submodule.span (K i) (Set.range (fun c r => M i r c)) = U i)
    (keep : ∀ i (S : Finset (B i)), S.card < finrank (K i) (U i) →
      Submodule.span (K i) ((fun c r => M i r c) '' {a | den i a ∉ S}) = U i) :
    ∃ (n : I → ℕ) (ix : ∀ i, Fin (n i) → C i),
      WordTime x (fun i => marks (n i)) ∧ MapTime x (fun i => Numbering.fin (n i)) f ix ∧
      (∀ i, Function.Injective (den i ∘ ix i)) ∧
      (∀ i, LinearIndependent (K i) (fun j r => M i r (ix i j))) ∧
      (∀ i, Submodule.span (K i) (Set.range (fun j r => M i r (ix i j))) = U i) ∧
      ∀ i, n i = finrank (K i) (U i) := by
  choose s start step keys ind full using fun i =>
    fresh_sequence (f i) (U i) (den i) (fun c r => M i r c) (keep i)
  have size := h.rankTime rows cols field span
  have select := h.freshFold (den := den) rows cols field same size s start step
  let pred (i : I) := s i (finrank (K i) (U i))
  let num (i : I) := (f i).subtype (pred i)
  let ix (i : I) (j : Fin (num i).size) := ((num i).elem j).val
  have basis (i : I) : LinearIndependent (K i) (fun j r => M i r (ix i j)) :=
    (ind i).comp (num i).elem (num i).elem.injective
  have eq (i : I) : Submodule.span (K i) (Set.range (fun j r => M i r (ix i j))) = U i := by
    have ran : Set.range (fun j r => M i r (ix i j)) =
        Set.range (fun a : {c // pred i c} => fun r => M i r a.val) :=
      (num i).elem.surjective.range_comp (fun a : {c // pred i c} => fun r => M i r a.val)
    rw [ran]
    exact full i
  refine ⟨fun i => (num i).size, ix, select.sizeSubtype cols, select.enum cols,
    fun i => (keys i).comp (num i).elem.injective, basis, eq, ?_⟩
  intro i
  rw [← eq, finrank_span_eq_card (basis i), Fintype.card_fin]

#print axioms MatrixTime.distinctColumns

end Andreev.Bit
