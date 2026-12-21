import GridPartsTime
import GridUnpad
import GridParts
import GridTape

namespace Andreev.Bit

open Andreev.Lines DG285.Plane Andreev.Network

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (F i)] [∀ i, Field (K i)]
  [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {f : ∀ i, Numbering (F i)} {z : ∀ i, Numbering (K i)}
  {t : ∀ i, Tower (F i) (K i)} {n s k : I → ℕ} {u : ∀ i, Scheme (F i) (s i)}
  {g : ∀ i, KeptGrid (t i) (u i) (k i)} {c : ∀ i, DG285.Grid.Circuit (n i) (s i)}
  {acc : ∀ i, (Fin (n i) → Bool) → Prop} {a : ∀ i, ReadableTable (K i) (k i) (acc i)}

theorem GridTime.forward (h : GridTime x f z g) (sc : GridCircuitTime x c)
    (spec : ∀ i, GridSpec (g i) (c i) (a i))
    (big : ∀ i, 8*(s i-1) < Fintype.card (F i))
    (below : ∀ i, k i < Fintype.card (K i))
    (b : ∀ i, {v // acc i v}) (bits : WordTime x (fun i => List.ofFn (b i).val)) :
    WordTime x (fun i => bitTape (z i).elem (forwardPoly (a i) (b i))) := by
  choose p eq rep using fun i => (spec i).original (big i) (b i)
  choose U V parts smallU smallV rows cols using fun i =>
    grid_parts (lt_of_lt_of_le Nat.zero_lt_two (size_ge_two (c i))) (p i).property.1 (rep i)
  obtain ⟨left,right⟩ := h.tower.componentsTime (b := fun i => (b i).val)
    h.scheme sc bits smallU smallV rows cols
  exact h.tape (p := fun i => forwardPoly (a i) (b i)) (U := U) (V := V)
    below (fun i => by rw [eq i,parts i]) left right

#print axioms GridTime.forward

end Andreev.Bit
