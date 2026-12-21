import PacketInput
import SettingClock

namespace Andreev.Bit

open Andreev.Subfield

namespace PacketRequest

/-- Each component of the setting input is readable from the explicit request. -/
theorem source :
    ExtensionTime word f k q ∧ SizeTime word v ∧
      MapTime word v k (fun i => i.a.x) ∧ MatrixTime word v v f M := by
  have input := WordTime.self word
  have base := input.left.left
  have ext := input.left.right
  have embedding := input.right.left
  have data := input.right.right
  exact ⟨⟨⟨base.left, base.right.left, base.right.right⟩,
      ⟨ext.left, ext.right.left, ext.right.right⟩, embedding.left, embedding.right⟩,
    data.left, data.right.left, data.right.right⟩

/-- The request word alone provides the time bounds for constructing a setting. -/
theorem setup :
    ∃ (b : ∀ i : PacketRequest, OrbitBasis i.a) (g : ∀ i : PacketRequest, Front i.a)
      (t : ∀ i : PacketRequest, Tune i.q) (s : ∀ i, Setting (b i) (g i) (t i) i.M),
      SettingClock word v f k s := by
  obtain ⟨extension, size, sites, matrix⟩ := source
  obtain ⟨b, g, t, _, _, solve⟩ := extension.configure size sites
  obtain ⟨s, clock⟩ := solve M matrix
  exact ⟨b, g, t, s, clock⟩

end PacketRequest

#print axioms PacketRequest.source
#print axioms PacketRequest.setup

end Andreev.Bit
