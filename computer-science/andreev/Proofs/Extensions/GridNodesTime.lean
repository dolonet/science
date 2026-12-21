import TakeSubset
import RankTime

namespace Andreev.Bit

/-- Enumerate the first requested number of passing nodes in their inherited order. -/
theorem TestTime.gridNodes {I : Type*} {A : Type} [Fintype A] {x : I → List A}
    {K : I → Type} [∀ i, Fintype (K i)]
    {z : ∀ i, Numbering (K i)} {S : ∀ i, Finset (K i)} {m : I → ℕ}
    (h : TestTime x z (fun i a => a ∈ S i)) (size : SizeTime x z)
    (count : WordTime x (fun i => marks (m i))) (room : ∀ i, m i ≤ (S i).card) :
    ∃ a : ∀ i, Fin (m i) → K i, MapTime x (fun i => Numbering.fin (m i)) z a ∧
      (∀ i, Function.Injective (a i)) ∧ ∀ i j, a i j ∈ S i := by
  classical
  let selected (i : I) := (z i).subtype (fun a => a ∈ S i)
  have capacity (i : I) : m i ≤ (selected i).size := by
    simpa only [Numbering.size_card, Fintype.card_coe] using room i
  let initial (i : I) := Fin.castLEEmb (capacity i)
  have prefixSize : SizeTime x (fun i => Numbering.fin (m i)) := count
  have selectedSize : SizeTime x (fun i => Numbering.fin (selected i).size) := h.sizeSubtype size
  have prefixTime : MapTime x (fun i => Numbering.fin (m i))
      (fun i => Numbering.fin (selected i).size) (fun i j => initial i j) := by
    refine MapTime.build _ prefixSize selectedSize ?_
    intro J B _ y s j _env idx
    exact idx
  exact ⟨fun i j => ((selected i).elem (initial i j)).val,
    (h.enum size).comp prefixTime prefixSize selectedSize size,
    fun i => Subtype.val_injective.comp ((selected i).elem.injective.comp (initial i).injective),
    fun i j => ((selected i).elem (initial i j)).property⟩

#print axioms Andreev.Bit.TestTime.gridNodes

end Andreev.Bit
