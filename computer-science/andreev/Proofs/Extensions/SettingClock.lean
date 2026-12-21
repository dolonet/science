import PacketRhs
import PacketSetup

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

structure SettingClock (x : I → List A) (v : ∀ i, Numbering (V i))
    (f : ∀ i, Numbering (F i)) (k : ∀ i, Numbering (K i))
    (s : ∀ i, Setting (b i) (g i) (t i) (M i)) : Prop where
  nodes : PacketClock x v f k b g
  tune : TuneClock x f k t
  knobs : MapTime x (fun i => (v i).prod (v i)) k (fun i => (s i).l)

variable [Fintype A]

theorem SettingClock.pull (h : SettingClock x v f k s) (u : J → I)
    (env : WordTime y (fun j => x (u j))) :
    SettingClock y (fun j => v (u j)) (fun j => f (u j)) (fun j => k (u j))
      (fun j => s (u j)) :=
  ⟨h.nodes.pull u env, h.tune.pull u env, h.knobs.pull u env⟩

theorem ExtensionTime.configure (h : ExtensionTime x f k q)
    (sz : SizeTime x v) (site : MapTime x v k (fun i => (a i).x)) :
    ∃ (b : ∀ i, OrbitBasis (a i)) (g : ∀ i, Front (a i)) (t : ∀ i, Tune (q i)),
      PacketClock x v f k b g ∧ TuneClock x f k t ∧
      ∀ M : ∀ i, Matrix (V i) (V i) (F i), MatrixTime x v v f M →
        ∃ s : ∀ i, Setting (b i) (g i) (t i) (M i), SettingClock x v f k s := by
  obtain ⟨b,g,nodes⟩ := h.packet sz site
  obtain ⟨t,tune,rank⟩ := nodes.tune
  refine ⟨b,g,t,nodes,tune,?_⟩
  intro M hm
  obtain ⟨s,knobs⟩ := nodes.solve tune rank hm
  exact ⟨s,nodes,tune,knobs⟩

#print axioms SettingClock
#print axioms SettingClock.pull
#print axioms ExtensionTime.configure

end Andreev.Bit
