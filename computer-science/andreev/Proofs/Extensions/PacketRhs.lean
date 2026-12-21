import PacketTune
import ChooseSetting
import SolveTime

namespace Andreev.Bit

open Andreev.Subfield

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F K V : I → Type} [∀ i, Field (F i)] [∀ i, Field (K i)]
  [∀ i, Algebra (F i) (K i)] [∀ i, Fintype (F i)] [∀ i, Fintype (K i)]
  {f : ∀ i, Numbering (F i)} {k : ∀ i, Numbering (K i)}
  {r : I → ℕ} {q : ∀ i, Extension (F i) (K i) (r i)}
  [∀ i, Fintype (V i)] {v : ∀ i, Numbering (V i)} {a : ∀ i, Sites (q i) (V i)}
  {b : ∀ i, OrbitBasis (a i)} {g : ∀ i, Front (a i)}
  [Fintype A] [∀ i, DecidableEq (K i)] {t : ∀ i, Tune (q i)}
  {M : ∀ i, Matrix (V i) (V i) (F i)}
  (h : PacketClock x v f k b g) (ht : TuneClock x f k t)

theorem PacketClock.rhs (hm : MatrixTime x v v f M) :
    MapTime x (fun i => (v i).prod (v i)) k (fun i => (b i).rhs (g i) (t i) (M i)) := by
  refine MapTime.build _ (h.sites.prod h.sites) h.field.ext.size ?_
  intro U C _ w s p env hp
  have H := h.pull s env
  have T := ht.pull s env
  have ops := H.field.ext
  have target := H.field.lift ((hm.pull s env).apply H.sites H.field.base.size
    (hp.fst H.sites) (hp.snd H.sites))
  refine ops.sub target (ops.sum (H.sites.prod H.sites)
    (fun u j => (b (s u)).entry (g (s u)) (t (s u)) j 0 (p u)) ?_)
  intro L D _ z r j enc hj
  have H' := H.pull r enc
  exact H'.entry (T.pull r enc) (hp.pull r enc) hj H'.field.ext.zero

theorem PacketClock.solve (rank : ∀ i, LinearIndependent (K i) ((b i).effect (g i) (t i)))
    (hm : MatrixTime x v v f M) :
    ∃ s : ∀ i, Setting (b i) (g i) (t i) (M i),
      MapTime x (fun i => (v i).prod (v i)) k (fun i => (s i).l) := by
  choose s spec using fun i => (b i).configure (g i) (t i) (rank i) (M i)
  have size := h.sites.prod h.sites
  exact ⟨s,(h.system ht).uniqueSolution size size h.field.ext (h.rhs ht hm) spec⟩

#print axioms PacketClock.rhs
#print axioms PacketClock.solve

end Andreev.Bit
