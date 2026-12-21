import TimedTick
import AllRules
import PriorSources
import PriorRoot
import PriorReturns

namespace Andreev.Bit

universe u

variable {I J : Type u} {A B : Type} {x : I → List A} {w : J → List B}
  {s d k : I → ℕ} {p : ∀ i, Panel (d i)} {v : ∀ i, Fin (s i) → Bool}
  {S R : ∀ i, Lane (d i) → Bool}

structure ReadySignals (x : I → List A) (s d k : I → ℕ) (p : ∀ i, Panel (d i))
    (v : ∀ i, Fin (s i) → Bool) (S R : ∀ i, Lane (d i) → Bool) : Prop where
  input : PanelInputTime x s d p v
  wire : ∀ i, Wiring ((p i).program (s i)) (v i) (S i) (R i)
  read : ∀ (J : Type u) {B : Type} [Fintype B] {w : J → List B} (f : J → I)
    {a : ∀ j, PackSite (d (f j))}, WordTime w (fun j => x (f j)) →
    ValueTime w (fun j => siteNumber (d (f j))) a →
    SiteTime w (s ∘ f) (d ∘ f) a
      (fun j => priorRecord (k (f j)) (S (f j)) (R (f j)) (a j))
      (fun j => observed (priorRecord (k (f j)) (S (f j)) (R (f j)))
        (v (f j)) (p (f j)) (a j))

theorem ReadySignals.pull [Fintype A] [Fintype B] (t : ReadySignals x s d k p v S R) (f : J → I)
    (env : WordTime w (fun j => x (f j))) :
    ReadySignals w (s ∘ f) (d ∘ f) (k ∘ f) (fun j => p (f j)) (fun j => v (f j))
      (fun j => S (f j)) (fun j => R (f j)) :=
  ⟨t.input.pull f env, fun j => t.wire (f j),
   fun U _ _ _ g _ sub arg => t.read U (f ∘ g) (sub.trans (env.reindex g)) arg⟩

theorem ReadySignals.here [Fintype A] (t : ReadySignals x s d k p v S R)
    {a : ∀ i, Lane (d i)} (arg : ValueTime x (fun i => laneNumber (d i)) a) :
    SiteTime x s d (fun i => (a i).cell)
      (fun i => priorRecord (k i) (S i) (R i) (a i).cell)
      (fun i => observed (priorRecord (k i) (S i) (R i)) (v i) (p i) (a i).cell) :=
  t.read I id (WordTime.self _) (arg.cell t.input.layout.depth t.input.layout.width)

#print axioms ReadySignals.pull
#print axioms ReadySignals.here

end Andreev.Bit
