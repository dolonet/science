import ProjectedFamily
import ImageTables

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K V Q C R H : I → Type} [∀ i, Field (K i)] [∀ i, AddCommGroup (V i)]
  [∀ i, Module (K i) (V i)] [∀ i, AddCommGroup (Q i)] [∀ i, Module (K i) (Q i)]
  [∀ i, Fintype (C i)] [∀ i, Fintype (R i)]
  {e : ∀ i, Numbering (R i)} {f : ∀ i, Numbering (C i)}
  {d : ∀ i, Numbering (H i)} {k : ∀ i, Numbering (K i)}

theorem MatrixTime.projected (v : ∀ i, C i → V i)
    (hv : ∀ i, Submodule.span (K i) (Set.range (v i)) = ⊤)
    (p : ∀ i, V i →ₗ[K i] Q i) (b : ∀ i, Q i →ₗ[K i] (R i → K i))
    (hb : ∀ i, Function.Injective (b i)) (g : ∀ i, V i →ₗ[K i] (H i → K i))
    (M : MatrixTime x e f k (fun i => generatorMatrix (v i) ((b i).comp (p i))))
    (P : MatrixTime x d f k (fun i => generatorMatrix (v i) (g i)))
    (rs : SizeTime x e) (cs : SizeTime x f) (hs : SizeTime x d) (field : FieldTime x k) :
    MatrixTime x d f k (fun i r c =>
      g i (clearConstraints (e i) (f i) (v i) (hv i) (p i) (b i) (hb i) (v i c)).val r) := by
  simp only [clearConstraints_table]
  exact P.difference (M.solveImage M P rs cs cs hs field) hs cs field

#print axioms MatrixTime.projected

end Andreev.Bit
