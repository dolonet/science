import ImageTime
import ScoreTime

namespace Andreev.Bit

open Andreev.Word

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)] [∀ i, DecidableEq (K i)]
  {e : ∀ i, Numbering (K i)} {L : I → ℕ} {t : ∀ i, ShortFamily (K i) (L i)}

theorem FieldTime.chooseLight (field : FieldTime x e)
    (hc : ValueTime x e (fun i => (t i).c)) (hw : WordsTime x e (fun i => (t i).w)) :
    ∃ S : ∀ i, Finset (Option (K i)),
      TestTime x (fun i => (e i).option) (fun i a => a ∈ S i) ∧
      ∀ i, Fintype.card (K i) ≤ 8 * (S i).card ∧ Light (t i).images (S i) := by
  obtain ⟨S,hs,h⟩ := (field.images hc hw).selectLight field.size.option (fun i => (t i).dense)
  exact ⟨S,hs,fun i => ⟨(show Fintype.card (K i) ≤ Fintype.card (Option (K i))
    by simp).trans (h i).1,(h i).2⟩⟩

#print axioms FieldTime.chooseLight

end Andreev.Bit
