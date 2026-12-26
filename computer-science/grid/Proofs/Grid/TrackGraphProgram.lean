import Grid.ClosedFinite
import Grid.LanguageClock

/-! A finite controller over a fixed number of local work heads.
The receiver of an output event is outside this accepting machine. -/
namespace Grid.TrackGraph

open Closed

structure Program (r q choices : ℕ) where
  start : Fin q
  accepting : Finset (Fin q)
  transition : Fin q → (Head r → Symbol) → Fin choices → Option (LocalCommand r q)

abbrev State (r q : ℕ) := Fin q × Store r

namespace Program
variable {r q choices : ℕ} (P : Program r q choices)

def ofFinite (M : FiniteMachine r q) (accepting : Finset (Fin q)) : Program r q 1 :=
  ⟨M.start,accepting,fun pc read _ => M.transition pc read⟩

def startOn (x : List Bool) : State r q := (P.start,Store.start r x)

def read (s : Store r) (h : Head r) : Symbol := (h.get s).symbol

def applyCommand (s : State r q) (c : LocalCommand r q) : State r q :=
  (c.next,c.effect.run s.2)

def Step (s t : State r q) : Prop :=
  ∃ k c, P.transition s.1 (read s.2) k = some c ∧ t = applyCommand s c

def Reach (x : List Bool) (s : State r q) : Prop :=
  Relation.ReflTransGen P.Step (P.startOn x) s

def Accepts (x : List Bool) : Prop := ∃ s, P.Reach x s ∧ s.1 ∈ P.accepting

def LogBound : Prop :=
  ∃ K : ℕ, ∀ x s, P.Reach x s → ∀ i, (s.2.work i).size ≤ K*LogGraph.logWidth x.length

@[simp] theorem effect_source_bits (s : Store r) (a : Effect r) :
    (a.run s).source.bits = s.source.bits := by
  cases a with
  | stay => rfl
  | move h d => exact Atom.next_source s (.move h d)
  | write i b => rfl

theorem reachable_source {x : List Bool} {s : State r q} (h : P.Reach x s) :
    s.2.source.bits = x := by
  induction h with
  | refl => rfl
  | tail _ h ih =>
    obtain ⟨k,c,_,rfl⟩ := h
    exact (effect_source_bits _ _).trans ih

theorem step_deterministic (M : Program r q 1) {s t u : State r q}
    (ht : M.Step s t) (hu : M.Step s u) : t = u := by
  obtain ⟨k,c,hc,rfl⟩ := ht
  obtain ⟨j,d,hd,rfl⟩ := hu
  rw [Subsingleton.elim j k,hc] at hd
  cases hd
  rfl

end Program
end Grid.TrackGraph
