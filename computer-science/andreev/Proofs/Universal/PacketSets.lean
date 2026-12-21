import PacketClock
import PacketRows
import ImageRows
import RoutePredicate
import NodalTime

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}

variable [Fintype A] [∀ i, DecidableEq (K i)] (h : PacketClock x v f k b g)

theorem PacketClock.back :
    TestTime x k (fun i z => z ∈ (b i).B) := by
  have len : SizeTime x (fun i => Numbering.fin (r i)) := h.field.length
  have img := h.nodes.imageSet ((h.sites.prod h.sites).prod len) h.field.ext.size
  simpa only [OrbitBasis.B, Finset.mem_map, Function.Embedding.coeFn_mk,
    Finset.mem_image] using img

theorem PacketClock.rows :
    TestTime x k (fun i z => z ∈ (b i).rows (g i)) := by
  have ix := h.sites.prod h.sites
  have t := h.starts.imageSet ix h.field.ext.size
  have w := h.chosen.imageSet ix h.field.ext.size
  refine TestTime.build _ h.field.ext.size ?_
  intro U C _ z s a env ha
  have ht := (t.pull s env).apply ha
  have hw := (w.pull s env).apply ha
  simpa only [OrbitBasis.rows, Finset.mem_union] using
    (((h.front.pull s env).apply ha).truthOr ht).truthOr hw

#print axioms PacketClock.back
#print axioms PacketClock.rows

end Andreev.Bit
