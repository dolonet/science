import PacketSets
import ChooseFront

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}

variable [Fintype A]

theorem ExtensionTime.packet (h : ExtensionTime x f k q)
    (sz : SizeTime x v) (site : MapTime x v k (fun i => (a i).x)) :
    ∃ (b : ∀ i, OrbitBasis (a i)) (g : ∀ i, Front (a i)), PacketClock x v f k b g := by
  obtain ⟨b, chosen⟩ := h.select sz site
  obtain ⟨g, cover⟩ := h.front sz site
  exact ⟨b,g,h,sz,site,cover,chosen⟩

#print axioms ExtensionTime.packet

end Andreev.Bit
