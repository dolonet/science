import OrbitSelect
import PacketNodes

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}

structure PacketClock (x : I → List A) (v : ∀ i, Numbering (V i))
    (f : ∀ i, Numbering (F i)) (k : ∀ i, Numbering (K i))
    (b : ∀ i, OrbitBasis (a i)) (g : ∀ i, Front (a i)) : Prop where
  field : ExtensionTime x f k q
  sites : SizeTime x v
  point : MapTime x v k (fun i => (a i).x)
  front : TestTime x k (fun i z => z ∈ (g i).A)
  chosen : MapTime x (fun i => (v i).prod (v i)) k (fun i => (b i).w)

variable [Fintype A] (h : PacketClock x v f k b g)

theorem PacketClock.pull (s : J → I) (env : WordTime y (fun j => x (s j))) :
    PacketClock y (fun j => v (s j)) (fun j => f (s j)) (fun j => k (s j))
      (fun j => b (s j)) (fun j => g (s j)) :=
  ⟨h.field.pull s env, h.sites.pull s env, h.point.pull s env,
    h.front.pull s env, h.chosen.pull s env⟩

theorem PacketClock.starts :
    MapTime x (fun i => (v i).prod (v i)) k (fun i => (b i).t) := by
  refine MapTime.build _ (h.sites.prod h.sites) h.field.ext.size ?_
  intro U C _ w s p env hp
  have tower := h.field.pull s env
  exact tower.conj ((h.chosen.pull s env).apply tower.ext.size hp)

theorem PacketClock.nodes :
    MapTime x (fun i => ((v i).prod (v i)).prod (Numbering.fin (r i))) k
      (fun i => (b i).node) := by
  have len : SizeTime x (fun i => Numbering.fin (r i)) := h.field.length
  refine MapTime.build _ ((h.sites.prod h.sites).prod len) h.field.ext.size ?_
  intro U C _ w s p env hp
  have tower := h.field.pull s env
  have count := len.pull s env
  exact tower.iter ((h.starts.pull s env).apply tower.ext.size (hp.fst count)) (hp.snd count)

#print axioms PacketClock
#print axioms PacketClock.pull
#print axioms PacketClock.starts
#print axioms PacketClock.nodes

end Andreev.Bit
