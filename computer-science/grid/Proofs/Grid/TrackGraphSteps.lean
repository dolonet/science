import Grid.TrackGraphMachine

/-! Deterministic microsteps and exact-time paths. A forced segment can
be removed from the start of any accepting run. -/
namespace Grid.TrackGraph

open LogGraph (Move headStep inputSymbol)
variable {r q choices n W : ℕ}

def moveHead {W : ℕ} (p : Fin W) : Move → Option (Fin W)
  | .stay => some p
  | .left => if h : 0 < p.val then some ⟨p.val-1,by omega⟩ else none
  | .right => if h : p.val+1 < W then some ⟨p.val+1,h⟩ else none

theorem moveHead_exact {W : ℕ} (p v : Fin W) (d : Move) :
    moveHead p d = some v ↔ headStep d p v := by
  cases d with
  | stay => simp [moveHead,headStep,eq_comm]
  | left =>
    simp only [moveHead,headStep]
    split
    · rw [Option.some.injEq,Fin.ext_iff]
      change p.val-1 = v.val ↔ v.val+1 = p.val
      omega
    · simp
      omega
  | right =>
    simp only [moveHead,headStep]
    split
    · simp [Fin.ext_iff,eq_comm]
    · simp
      have := v.isLt
      omega

namespace Picture

def apply (s : Picture r q n W) (a : Action r q) : Option (Picture r q n W) := do
  let i ← moveHead s.inputHead a.inputMove
  let w ← moveHead s.workHead a.workMove
  return ⟨a.next,i,w,Function.update s.tape s.workHead a.write⟩

theorem apply_exact (s t : Picture r q n W) (a : Action r q) :
    s.apply a = some t ↔ t.control = a.next ∧ headStep a.inputMove s.inputHead t.inputHead ∧
      headStep a.workMove s.workHead t.workHead ∧ t.tape = Function.update s.tape s.workHead a.write := by
  simp only [← moveHead_exact]
  cases hi : moveHead s.inputHead a.inputMove <;> cases hw : moveHead s.workHead a.workMove <;>
    cases t <;> simp [apply,hi,hw,eq_comm, and_left_comm, and_comm]

variable (P : Program r q choices) (x : Source n)

def optionStep (s : Picture r q n W) (c : Option (Fin choices)) :=
  (micro P s.control (inputSymbol x s.inputHead) (s.tape s.workHead) c).bind s.apply

theorem step_choice (s t : Picture r q n W) : Step P x s t ↔ ∃ c, optionStep P x s c = some t := by
  constructor
  · rintro ⟨c,a,h,hs⟩
    exact ⟨c,by rw [optionStep,h,Option.some_bind]; exact (apply_exact ..).mpr hs⟩
  · rintro ⟨c,h⟩
    unfold optionStep at h
    cases hv : micro P s.control (inputSymbol x s.inputHead) (s.tape s.workHead) c with
    | none => simp [hv] at h
    | some a => exact ⟨c,a,hv,(apply_exact ..).mp (by rwa [hv,Option.some_bind] at h)⟩

def choosing : Control r q → Prop
  | .choose .. => True
  | _ => False

theorem private_choice {s t : Picture r q n W} (h : ¬choosing s.control) :
    Step P x s t ↔ optionStep P x s none = some t := by
  rw [step_choice]
  constructor
  · rintro ⟨c,hc⟩
    cases c with
    | none => exact hc
    | some k =>
      simp only [optionStep,micro] at hc
      cases hv : s.control <;> simp_all [choosing]
  · exact fun hz => ⟨none,hz⟩

theorem unique_of_fixed {s t : Picture r q n W} (h : ¬choosing s.control)
    (ha : fixed P s.control (inputSymbol x s.inputHead) (s.tape s.workHead) = some a)
    (ht : s.apply a = some t) (u : Picture r q n W) : Step P x s u ↔ u = t := by
  rw [private_choice P x h,optionStep,micro,ha,Option.some_bind,ht]
  simp [eq_comm]

end Picture

inductive Walk (P : Program r q choices) (x : Source n) :
    ℕ → Picture r q n W → Picture r q n W → Prop
  | nil (s) : Walk P x 0 s s
  | cons : Picture.Step P x s t → Walk P x k t u → Walk P x (k+1) s u

inductive Forces (P : Program r q choices) (x : Source n) :
    ℕ → Picture r q n W → Picture r q n W → Prop
  | nil (s) : Forces P x 0 s s
  | cons : (¬accepting P s.control) → (∀ v, Picture.Step P x s v ↔ v = t) →
      Forces P x k t u → Forces P x (k+1) s u

namespace Walk
variable {P : Program r q choices} {x : Source n} {s t u : Picture r q n W} {k l : ℕ}

theorem reach (h : Walk P x k s t) : Relation.ReflTransGen (Picture.Step P x) s t := by
  induction h with
  | nil => exact .refl
  | cons h _ ih => exact ih.head h

theorem of_reach (h : Relation.ReflTransGen (Picture.Step P x) s t) : ∃ k, Walk P x k s t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨0,.nil _⟩
  | head h _ ih => obtain ⟨k,hk⟩ := ih; exact ⟨k+1,.cons h hk⟩

theorem prepend (h : Walk P x k s t) (g : Walk P x l t u) : Walk P x (k+l) s u := by
  induction h with
  | nil => simpa using g
  | cons h _ ih => rw [Nat.succ_add]; exact .cons h (ih g)

end Walk

namespace Forces
variable {P : Program r q choices} {x : Source n} {s t u : Picture r q n W} {k l : ℕ}

theorem one (h : ¬accepting P s.control) (hf : ∀ v, Picture.Step P x s v ↔ v = t) :
    Forces P x 1 s t := .cons h hf (.nil _)

theorem append (h : Forces P x k s t) (g : Forces P x l t u) : Forces P x (k+l) s u := by
  induction h with
  | nil => simpa using g
  | cons ha hs _ ih => rw [Nat.succ_add]; exact .cons ha hs (ih g)

theorem walk (h : Forces P x k s t) : Walk P x k s t := by
  induction h with
  | nil => exact .nil _
  | cons _ hf _ ih => exact .cons ((hf _).mpr rfl) ih

theorem split (h : Forces P x k s t) (g : Walk P x l s u) (ha : accepting P u.control) :
    ∃ j, l = k+j ∧ Walk P x j t u := by
  induction h generalizing l with
  | nil => exact ⟨l,by simp,g⟩
  | cons hn hf _ ih =>
    cases g with
    | nil => exact (hn ha).elim
    | cons hd hg =>
      have e := (hf _).mp hd
      subst e
      obtain ⟨j,hj,hg⟩ := ih hg
      exact ⟨j,by omega,hg⟩

end Forces
end Grid.TrackGraph
