import ExactLoop
import ExactCandidate
import TableFold

namespace Andreev.Bit

open Andreev.ExactRoute

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {V : I → Type} [∀ i, DecidableEq (V i)] {e : ∀ i, Numbering (V i)}
  {R : ∀ i, V i → Finset (V i)} {S : ∀ i, Finset (V i)} {m : ∀ i, V i × V i → V i}
  {p : ∀ i, V i × V i} {k : I → ℕ}

theorem TestTime.twelveEntry (h : TestTime x (fun i => (e i).prod (e i))
    (fun i p => p.2 ∈ R i p.1)) (n : SizeTime x e)
    (hs : TestTime x e (fun i a => a ∈ S i)) (hl : ∀ i, Light (R i) (S i))
    (hm : MapTime x (fun i => (e i).prod (e i)) e m)
    (hk : WordTime x (fun i => marks (k i)))
    (hp : ValueTime x (fun i => (e i).prod (e i)) p) :
    ValueTime x e (fun i => twelveStep (e i) (hl i) (k i) (m i) (p i)) := by
  let active (i : I) := twelveDue (e i) (R i) (S i) (k i) (p i)
  have test : WordTime x (fun i => [truthBit (active i)]) :=
    (hs.apply (hp.fst n)).truthAnd ((hs.apply (hp.snd n)).truthAnd
      ((h.meetTick n hp).equal hk).ofDecide)
  refine test.truthCases ?_ ?_
  · let J := {i // active i}
    let s (j : J) := j.val
    have env := WordTime.self (fun j : J => x (s j))
    have candidates := (h.freeTwelveTest n hs hm hp).pull s env
    have found := candidates.first (n.pull s env) (fun j =>
      freeTwelve_exists (hl (s j)) (meetTick_order _ _) (m (s j)) (p (s j))
        j.property.1 j.property.2.1)
    refine found.congr (fun _ => rfl) ?_
    intro j
    dsimp only
    rw [twelveStep,dif_pos j.property]
  · refine ((hm.apply n hp).reindex Subtype.val).congr (fun _ => rfl) ?_
    intro j
    dsimp only
    rw [twelveStep,dif_neg j.property]

theorem TestTime.twelveTable (h : TestTime x (fun i => (e i).prod (e i))
    (fun i p => p.2 ∈ R i p.1)) (n : SizeTime x e)
    (hs : TestTime x e (fun i a => a ∈ S i)) (hl : ∀ i, Light (R i) (S i)) :
    ∃ m : ∀ i, V i × V i → V i, MapTime x (fun i => (e i).prod (e i)) e m ∧
      ∀ i, Balanced (R i) (S i) (fun a b => m i (a,b)) := by
  refine ⟨_,?_,fun i => twelveState_correct (e i) (hl i)⟩
  refine MapTime.fold (n.prod n) n n.meetTicks (fun i => twelveState (e i) (hl i)) ?_ ?_
  · refine MapTime.build _ (n.prod n) n ?_
    intro J B _ y s p env arg
    exact arg.fst (n.pull s env)
  · intro J B _ y s j env pos state
    have sz := n.pull s env
    refine MapTime.build _ (sz.prod sz) sz ?_
    intro T C _ z u a env' arg
    have base := env'.trans (env.reindex u)
    exact (h.pull (s ∘ u) base).twelveEntry (n.pull (s ∘ u) base) (hs.pull (s ∘ u) base)
      (fun r => hl (s (u r))) (state.pull u env') (env'.trans (pos.reindex u)) arg

#print axioms TestTime.twelveEntry
#print axioms TestTime.twelveTable

end Andreev.Bit
