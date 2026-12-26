import Grid.GreedyRunStackStep

/-! Lift a whole finite stack computation to the ordinary one-work-tape
model. Every simulated instruction grows any stack by at most one. -/
namespace Grid.GreedyRun.Stacks
open ApproxRun Control
variable {S α : Type} {k : ℕ}

inductive Trace (M : Machine S α k) : ℕ → State S α k → State S α k → Prop
  | nil (s) : Trace M 0 s s
  | cons {n s t} (h : M.halt s.control = false)
      (tail : Trace M n (M.step s) t) : Trace M (n+1) s t

namespace Trace
variable {M : Machine S α k} {a b : ℕ} {s t u : State S α k}

theorem append (h : Trace M a s t) (h' : Trace M b t u) : Trace M (a+b) s u := by
  induction h with
  | nil => simpa only [Nat.zero_add] using h'
  | cons hn _ ih => rw [Nat.succ_add]; exact .cons hn (ih h')

theorem single (h : M.halt s.control = false) : Trace M 1 s (M.step s) := .cons h (.nil _)

theorem result (h : Trace M a s t) (ht : M.halt t.control = true) (slack : ℕ) :
    M.simulate (a+slack) s = some t.out.reverse := by
  induction h with
  | nil => cases slack <;> simp [Machine.simulate,ht]
  | cons e _ ih => simpa only [Nat.succ_add,Machine.simulate,e,Bool.false_eq_true,if_false] using ih ht

end Trace

theorem tape_simulate (M : Machine S α k) (s : State S α k) (t : Tape (Cell α k))
    (P : physical s t) (cap n : ℕ) (H : Bounded s cap) (out : List Bool)
    (ho : M.simulate n s = some out) :
    ∃ r ≤ n*(2*(cap+n)+4), ∃ u, Steps (tapeMachine M) r (base s t) u ∧
      (tapeMachine M).halt u.control = true ∧ u.out.reverse = out := by
  induction n generalizing s t cap with
  | zero =>
    unfold Machine.simulate at ho
    split at ho
    · rename_i h
      exact ⟨0,Nat.zero_le _,base s t,.nil _,h,Option.some.inj ho⟩
    · contradiction
  | succ n ih =>
    by_cases h : M.halt s.control = true
    · simp only [Machine.simulate,h,if_true] at ho
      exact ⟨0,Nat.zero_le _,base s t,.nil _,h,Option.some.inj ho⟩
    · have h' := Bool.eq_false_of_not_eq_true h
      simp only [Machine.simulate,h,if_false] at ho
      obtain ⟨r,hr,u,hu,hU⟩ := tape_step M s t h' P cap H
      obtain ⟨q,hq,v,hv,hA,hO⟩ := ih (M.step s) u hU (cap+1) (bounded_step M H) ho
      refine ⟨r+q,?_,v,hu.append hv,hA,hO⟩
      rw [show cap+1+n = cap+(n+1) by omega] at hq
      rw [Nat.succ_mul]
      omega

theorem tape_init (M : Machine S α k) (bits : List Bool) :
    ∃ t, Steps (tapeMachine M) 1 ((tapeMachine M).init bits) (base (M.init bits) t) ∧
      physical (M.init bits) t := by
  let t : Tape (Cell α k) := ⟨[],anchor,[]⟩
  refine ⟨t,Steps.single rfl,startTape,packed_empty,?_⟩
  have he : assign (fun _ => (vacant : Cell α k)) 0 anchor = startTape := by rfl
  rw [← he]
  exact (Stored.empty vacant).write anchor

variable [FiniteCode S] [FiniteCode α]

def toBit (M : Machine S α k) : BitMachine := BlockCode.lowerBit (tapeMachine M)

def tapeClock (n : ℕ) := 1+n*(2*n+4)

theorem toBit_simulate (M : Machine S α k) (bits : List Bool) (out : List Bool)
    (n : ℕ) (h : M.simulate n (M.init bits) = some out) (fuel : ℕ)
    (hf : tapeClock n*(1+3*BlockCode.width (Cell α k)) ≤ fuel) :
    (toBit M).simulate fuel ((toBit M).initial bits) = some out := by
  obtain ⟨t,ht,ht'⟩ := tape_init M bits
  obtain ⟨r,hr,u,hu,hu',ho⟩ := tape_simulate M (M.init bits) t ht' 0 n (fun _ => le_rfl) out h
  have hw : 1+r ≤ tapeClock n := by simp only [tapeClock,Nat.zero_add] at *; omega
  have he := (ht.append hu).result hu' (tapeClock n-(1+r))
  rw [Nat.add_sub_of_le hw,ho] at he
  apply BlockCode.lowerBit_result (tapeMachine M) (tapeClock n) bits out he fuel
  convert hf using 2
  ring

end Grid.GreedyRun.Stacks
