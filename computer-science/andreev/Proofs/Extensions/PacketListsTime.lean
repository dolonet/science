import PacketAuxTime
import PacketSiteTime

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}
  [∀ i, DecidableEq (K i)] {t : ∀ i, Tune (q i)}
  {M : ∀ i, Matrix (V i) (V i) (F i)} {s : ∀ i, Setting (b i) (g i) (t i) (M i)}

variable [Fintype A] (h : SettingClock x v f k s)

theorem SettingClock.lists {P : ∀ i, V i → F i → F i → Prop}
    (ht : TestTime x (fun i => (v i).prod ((f i).prod (f i)))
      (fun i p => P i p.1 p.2.1 p.2.2)) :
    TestTime x (fun i => (k i).prod (k i)) (fun i p => p.2 ∈ (s i).lists (P i) p.1) := by
  have size := h.nodes.field.ext.size
  refine TestTime.build _ (size.prod size) ?_
  intro U C _ w u p env hp
  have H := h.pull u env
  have card := H.nodes.field.ext.size
  have hz := hp.fst card
  have hw := hp.snd card
  exact (H.siteTest (P := fun i => P (u i)) (ht.pull u env) hz hw).truthAnd (H.auxTest hz hw)

#print axioms SettingClock.lists

end Andreev.Bit
