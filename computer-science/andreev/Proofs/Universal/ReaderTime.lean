import SettingsTime
import SiteTests

namespace Andreev.Bit

open Andreev.Two

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F K X J : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  [∀ i, DecidableEq (F i)] [∀ i, DecidableEq (K i)]
  [∀ i, Fintype (X i)] [∀ i, Fintype (J i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {e : ∀ i, Numbering (X i)} {j : ∀ i, Numbering (J i)}
  {q : ∀ i, SquareField (F i) (K i)} {u : ∀ i, X i ↪ Option (F i)}
  {r : ∀ i, J i → Reflection (F i)} {g : ∀ i, Geometry (q i) (u i) (r i)}
  {s : ∀ i, Settings (q i) (X i) (J i)}

theorem GeometryTime.reader (h : GeometryTime x e j f k g) (hs : SettingsTime x j f k s)
    {a : ∀ i, X i} {z : ∀ i, K i} (ha : ValueTime x e a) (hz : ValueTime x k z) :
    ValueTime x (fun i => (f i).prod (f i)) (fun i => (s i).reader (g i) (a i) (z i)) := by
  have ops := h.field.base
  have coords := h.field.coords hs.beta (fun i => (s i).moved) hz
  have slope := ops.nodalSlope h.front (h.chart.site.apply ops.size ha)
  have first := ops.div (coords.fst ops.size) slope
  have second := ops.div (coords.snd ops.size) (h.scale ha)
  exact first.pair second ops.size

#print axioms Andreev.Bit.GeometryTime.reader

end Andreev.Bit
