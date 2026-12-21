import FractionPool
import DistinctColumns

namespace Andreev.Bit

open FiniteDimensional

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {R C K B V : I → Type} {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {k : ∀ i, Numbering (K i)}
  [∀ i, Field (K i)] [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
  [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)]
  {den : ∀ i, C i → B i} {U : ∀ i, Submodule (K i) (V i)} {col : ∀ i, C i → V i}

/-- Select a basis of vectors with distinct keys using a matrix of their coordinates. -/
theorem MatrixTime.distinctAlong [∀ i, FiniteDimensional (K i) (V i)]
    (α : ∀ i, V i ≃ₗ[K i] (R i → K i))
    (h : MatrixTime x e f k (fun i r c => α i (col i c) r))
    (rows : SizeTime x e) (cols : SizeTime x f) (field : FieldTime x k)
    (same : TestTime x (fun i => (f i).prod (f i)) (fun i a => den i a.1 = den i a.2))
    (span : ∀ i, Submodule.span (K i) (Set.range (col i)) = U i)
    (keep : ∀ i (S : Finset (B i)), S.card < finrank (K i) (U i) →
      Submodule.span (K i) (col i '' {a | den i a ∉ S}) = U i) :
    ∃ (n : I → ℕ) (ix : ∀ i, Fin (n i) → C i),
      WordTime x (fun i => marks (n i)) ∧ MapTime x (fun i => Numbering.fin (n i)) f ix ∧
      (∀ i, Function.Injective (den i ∘ ix i)) ∧
      (∀ i, LinearIndependent (K i) (col i ∘ ix i)) ∧
      (∀ i, Submodule.span (K i) (Set.range (col i ∘ ix i)) = U i) ∧
      ∀ i, n i = finrank (K i) (U i) := by
  let W (i : I) := (U i).map (α i).toLinearMap
  have dimension (i : I) : finrank (K i) (W i) = finrank (K i) (U i) :=
    (α i).finrank_map_eq (U i)
  have mapRange (i : I) {J : Type} (v : J → V i) :
      (Submodule.span (K i) (Set.range v)).map (α i).toLinearMap =
        Submodule.span (K i) (Set.range ((α i) ∘ v)) := by
    rw [Submodule.map_span, Set.range_comp]
    rfl
  have spanCoords (i : I) :
      Submodule.span (K i) (Set.range ((α i) ∘ col i)) = W i := by
    rw [← mapRange, span i]
  have keepCoords (i : I) (S : Finset (B i)) (small : S.card < finrank (K i) (W i)) :
      Submodule.span (K i) (((α i) ∘ col i) '' {a | den i a ∉ S}) = W i := by
    have remaining := keep i S (by rwa [dimension i] at small)
    calc
      _ = Submodule.span (K i) ((α i).toLinearMap '' (col i '' {a | den i a ∉ S})) := by
        rw [Set.image_image]
        rfl
      _ = W i := by rw [← Submodule.map_span (α i).toLinearMap, remaining]
  obtain ⟨n, ix, size, indices, keys, ind, basis, rank⟩ :=
    h.distinctColumns (U := W) rows cols field same spanCoords keepCoords
  refine ⟨n, ix, size, indices, keys, ?_, ?_, fun i => (rank i).trans (dimension i)⟩
  · intro i
    exact LinearIndependent.of_comp (v := col i ∘ ix i) (α i).toLinearMap (ind i)
  · intro i
    apply Submodule.map_injective_of_injective (α i).injective
    change (Submodule.span (K i) (Set.range (col i ∘ ix i))).map (α i).toLinearMap = W i
    rw [mapRange]
    exact basis i

#print axioms MatrixTime.distinctAlong

end Andreev.Bit
