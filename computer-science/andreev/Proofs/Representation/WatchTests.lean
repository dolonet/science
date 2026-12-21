import WatchMenu
import WatchInverse
import WatchClock

namespace Andreev.Bit

open Andreev.Network Polynomial

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V E D K : I → Type} [∀ i, DecidableEq (V i)] [∀ i, Field (K i)]
  {H : ∀ i, Graph (V i) (E i) (D i)} {k : I → ℕ}
  {v : ∀ i, Numbering (V i)} {e : ∀ i, Numbering (E i)} {d : ∀ i, Numbering (D i)}
  {z : ∀ i, Numbering (K i)}
  {r : ∀ i, GraphTable (watchGraph (H i)) (K i) (k i)}

theorem GraphTableTime.originalRows
    (h : GraphTableTime x v (fun i => watchNum (v i) (e i)) z r)
    (edges : SizeTime x e) (size : SizeTime x z) :
    MapTime x e z (fun i j => (r i).address (.inl j)) ∧
      ∀ b, TestTime x (fun i => (e i).prod (z i)) (fun i p => p.2 ∈ (r i).part p.1 b) := by
  constructor
  · refine MapTime.build _ edges size ?_
    intro J B _ y s j env hj
    exact (h.address.pull s env).apply (size.pull s env) hj.inl
  · intro b
    refine TestTime.build _ (edges.prod size) ?_
    intro J B _ y s p env hp
    have sz := size.pull s env
    have row : ValueTime y (fun j => watchNum (v (s j)) (e (s j))) (fun j => .inl (p j).1) :=
      (hp.fst sz).inl
    have addr := (h.address.pull s env).apply sz row
    have old := (h.cells.pull s env).apply (addr.pair (hp.snd sz) sz)
    have bit := (h.bits.pull s env).apply (row.pair (hp.snd sz) sz)
    cases b
    · refine (old.truthAnd bit.truthNot).congr (fun _ => rfl) ?_
      intro j
      simp [GraphTable.part]
    · exact old.truthAnd bit

theorem GraphTableTime.testMenu
    (h : GraphTableTime x v (fun i => watchNum (v i) (e i)) z r)
    (edges : SizeTime x e) (size : SizeTime x z)
    (R : ∀ i, E i → Bool → Prop) (tests : ∀ b, TestTime x e (fun i a => R i a b)) :
    TestTime x (fun i => (z i).prod (z i)) (fun i p => p.2 ∈ (r i).menu (R i) p.1) := by
  refine TestTime.build _ (size.prod size) ?_
  intro J B _ y s p env hp
  have old := (h.cells.pull s env).apply hp
  refine old.truthAnd (TestTime.all ?_ (edges.pull s env))
  refine TestTime.build _ (edges.pull s env) ?_
  intro L C _ w t a input ha
  have sz := (size.pull s env).pull t input
  have row : ValueTime w (fun j => watchNum (v (s (t j))) (e (s (t j)))) (fun j => .inl (a j)) :=
    ha.inl
  have addr := ((h.address.pull s env).pull t input).apply sz row
  have pair := hp.pull t input
  have matchRow := addr.eq (pair.fst sz)
  have bit := ((h.bits.pull s env).pull t input).apply (row.pair (pair.snd sz) sz)
  have yes := (((tests true).pull s env).pull t input).apply ha
  have no := (((tests false).pull s env).pull t input).apply ha
  refine (matchRow.truthNot.truthOr ((bit.truthAnd yes).truthOr (bit.truthNot.truthAnd no))).congr (fun _ => rfl) ?_
  intro j
  dsimp only
  cases hbit : (r (s (t j))).read (.inl (a j)) (p (t j)).2 <;>
    simp [hbit, imp_iff_not_or]

#print axioms GraphTableTime.originalRows
#print axioms GraphTableTime.testMenu

end Andreev.Bit
