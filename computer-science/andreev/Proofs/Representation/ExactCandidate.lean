import TickOrder
import ExactFree

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V : I → Type} [∀ i, DecidableEq (V i)] {e : ∀ i, Numbering (V i)}
  {R : ∀ i, V i → Finset (V i)} {S : ∀ i, Finset (V i)}
  {m : ∀ i, V i × V i → V i} {p : ∀ i, V i × V i}

theorem TestTime.freeTwelveTest
    (h : TestTime x (fun i => (e i).prod (e i)) (fun i p => p.2 ∈ R i p.1))
    (n : SizeTime x e) (hs : TestTime x e (fun i a => a ∈ S i))
    (hm : MapTime x (fun i => (e i).prod (e i)) e m)
    (hp : ValueTime x (fun i => (e i).prod (e i)) p) :
    TestTime x e (fun i t =>
      freeTwelve (R i) (S i) (_root_.Andreev.Bit.meetTick (e i) (R i)) (m i) (p i) t) := by
  refine TestTime.build _ n ?_
  intro J B _ y s t env val
  have sz := n.pull s env
  have table := h.pull s env
  have rows := hs.pull s env
  have assignments := hm.pull s env
  have pairVal := hp.pull s env
  have first := pairVal.fst sz
  have second := pairVal.snd sz
  have hitFirst := table.apply (first.pair val sz)
  have hitSecond := table.apply (second.pair val sz)
  let pairWith (left : Bool) (j : J) (a z : V (s j)) : V (s j) × V (s j) :=
    if left then (a, z) else (z, a)
  let tick (i : I) := _root_.Andreev.Bit.meetTick (e i) (R i)
  have count (left : Bool) (a : ∀ j, V (s j))
      (ha : ValueTime y (fun j => e (s j)) a) :
      WordTime y (fun j => marks ((S (s j)).filter (fun z =>
        tick (s j) (pairWith left j (a j) z) < tick (s j) (p (s j)) ∧
        m (s j) (pairWith left j (a j) z) = t j)).card) := by
    refine TestTime.cardSet ?_ sz
    refine TestTime.build _ sz ?_
    intro K C _ w r z env' hz
    have sz' := sz.pull r env'
    have ha' := ha.pull r env'
    have arg : ValueTime w (fun k => (e (s (r k))).prod (e (s (r k))))
        (fun k => pairWith left (r k) (a (r k)) (z k)) := by
      cases left
      · exact hz.pair ha' sz'
      · exact ha'.pair hz sz'
    have table' := table.pull r env'
    have current := table'.meetTick sz' (pairVal.pull r env')
    have previous := table'.meetTick sz' arg
    have before := (previous.lt current).ofDecide
    have assigned := (assignments.pull r env').apply sz' arg
    have equal := assigned.eq (val.pull r env')
    have member := (rows.pull r env').apply hz
    refine (member.truthAnd (before.truthAnd equal)).congr (fun _ => rfl) ?_
    intro k
    simp only [Finset.mem_filter]
  have lowFirst := ((count true _ first).lt (WordTime.fixed y (marks 12))).ofDecide
  have lowSecond := ((count false _ second).lt (WordTime.fixed y (marks 12))).ofDecide
  refine ((hitFirst.truthAnd hitSecond).truthAnd (lowFirst.truthAnd lowSecond)).congr
    (fun _ => rfl) ?_
  intro j
  simp only [freeTwelve, Finset.mem_inter, pairWith, tick, Bool.false_eq_true, if_false, if_true]

#print axioms TestTime.freeTwelveTest

end Andreev.Bit
