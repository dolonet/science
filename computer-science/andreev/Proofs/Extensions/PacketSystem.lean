import PacketShare
import TuneClock
import PacketMatrix
import RankTest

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
  (h : PacketClock x v f k b g) (ht : TuneClock x f k t)

theorem PacketClock.entry {p j : ∀ i, V i × V i} {l : ∀ i, K i}
    (hp : ValueTime x (fun i => (v i).prod (v i)) p)
    (hj : ValueTime x (fun i => (v i).prod (v i)) j) (hl : ValueTime x k l) :
    ValueTime x k (fun i => (b i).entry (g i) (t i) (j i) (l i) (p i)) := by
  have start := h.starts.apply h.field.ext.size hj
  exact h.share (hp.fst h.sites) hj (ht.read hl (h.weight start (hp.snd h.sites)))

theorem PacketClock.system :
    MatrixTime x (fun i => (v i).prod (v i)) (fun i => (v i).prod (v i)) k
      (fun i => (b i).system (g i) (t i)) := by
  have ix := h.sites.prod h.sites
  refine MatrixTime.build _ ix ix h.field.ext.size ?_
  intro U C _ w s p j env hp hj
  have H := h.pull s env
  have T := ht.pull s env
  have ops := H.field.ext
  exact ops.sub (H.entry T hp hj ops.one) (H.entry T hp hj ops.zero)

theorem PacketClock.rank :
    WordTime x (fun i => [truthBit (LinearIndependent (K i) ((b i).effect (g i) (t i)))]) :=
  (h.system ht).independent (h.sites.prod h.sites) h.field.ext

#print axioms PacketClock.entry
#print axioms PacketClock.system
#print axioms PacketClock.rank

end Andreev.Bit
