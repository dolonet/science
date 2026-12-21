import PortUses

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n : I → ℕ} {p : ∀ i, PortUses (n i)} {a b v : ∀ i, Fin (n i)}

theorem UsesTime.pull {J : Type*} {B : Type} {y : J → List B} (h : UsesTime x p)
    (s : J → I) (env : WordTime y (fun j => x (s j))) : UsesTime y (fun j => p (s j)) :=
  ⟨h.size.pull s env, h.edges.pull s env⟩

theorem UsesTime.between (h : UsesTime x p)
    (producer : ValueTime x (fun i => Numbering.fin (n i)) v)
    (start : ValueTime x (fun i => Numbering.fin (n i)) a)
    (stop : ValueTime x (fun i => Numbering.fin (n i)) b) :
    WordTime x (fun i => [truthBit (∀ r, (p i).needs (v i) r → a i < r → ¬ r < b i)]) := by
  have test : TestTime x (fun i => Numbering.fin (n i))
      (fun i r => (p i).needs (v i) r ∧ a i < r ∧ r < b i) := by
    refine TestTime.build _ h.size ?_
    intro J B _ y s r env hr
    have e := (h.edges.pull s env).apply ((producer.pull s env).pair hr (h.size.pull s env))
    have l := WordTime.ofDecide (WordTime.lt (start.pull s env) hr)
    have u := WordTime.ofDecide (WordTime.lt hr (stop.pull s env))
    exact e.truthAnd (l.truthAnd u)
  refine (test.any h.size).truthNot.congr (fun _ => rfl) ?_
  intro i
  simp only [not_exists, not_and]

theorem UsesTime.next (h : UsesTime x p) :
    TestTime x (fun i => edgeOrder (n i)) (fun i e => (p i).next e.1 e.2) := by
  refine TestTime.build _ (h.size.prod h.size) ?_
  intro J B _ y s e env arg
  have g := h.pull s env
  have l := arg.fst g.size
  have r := arg.snd g.size
  unfold PortUses.next
  refine TestTime.any (TestTime.build _ g.size ?_) g.size
  intro L C _ z t u data hu
  have k := g.pull t data
  have a := l.pull t data
  have b := r.pull t data
  have earlier := WordTime.ofDecide (WordTime.lt a b)
  have old := (a.eq hu).truthOr (k.edges.apply (hu.pair a k.size))
  exact (k.edges.apply (hu.pair b k.size)).truthAnd
    (old.truthAnd (earlier.truthAnd (k.between hu a b)))

#print axioms UsesTime.pull
#print axioms UsesTime.between
#print axioms UsesTime.next

end Andreev.Bit
