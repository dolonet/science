import GridEmbedding
import GridWitnesses
import TowerTime
import EvenTower

namespace Andreev.Bit

open DG285.Plane Andreev.Lines

/-- Only the size of the smaller field is supplied, together with the ambient
field operations. The enumeration of the base field comes from fixed points. -/
theorem FieldTime.gridTower {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    {z : ∀ i, Numbering (K i)} (h : FieldTime x z)
    (p m r : I → ℕ) [∀ i, Fact (p i).Prime] (hm : ∀ i, m i ≠ 0) (hr : ∀ i, 2 ≤ r i)
    (card : ∀ i, Fintype.card (K i) = (p i ^ m i) ^ (2*r i))
    (base : WordTime x (fun i => marks (p i ^ m i))) :
    ∃ (f : ∀ i, Numbering (GaloisField (p i) (m i)))
      (t : ∀ i, Tower (GaloisField (p i) (m i)) (K i)), TowerTime x f z t := by
  let a := fun i => Classical.choice (even_tower (p i) (m i) (r i) (hm i) (hr i) (card i))
  have order : WordTime x (fun i => marks (Fintype.card (GaloisField (p i) (m i)))) := by
    refine base.congr (fun _ => rfl) ?_
    intro i
    rw [GaloisField.card (p i) (m i) (hm i)]
  obtain ⟨v,w,g⟩ := h.gridWitnesses a order
  obtain ⟨f,sz,emb⟩ := h.gridEmbedding v order
  exact ⟨f,v,h,sz,emb,w,g⟩

#print axioms FieldTime.gridTower

end Andreev.Bit
