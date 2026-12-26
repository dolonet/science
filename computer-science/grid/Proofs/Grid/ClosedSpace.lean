import Grid.ClosedCounter

/-! Prefix space follows from monotone allocation and deterministic
control. The measurement concerns allocated cells, including those
behind the head. Input and output are operated on by their own heads. -/
namespace Grid.Closed
open scoped BigOperators

namespace Atom

theorem size_mono (a : Atom r) (s : Store r) (i : Fin r) :
    (s.work i).size ≤ ((a.next s).work i).size := by
  cases a with
  | extend j =>
    by_cases h : i = j
    · subst j
      rw [next,Store.work_replace]
      cases hs : s.work i with
      | mk l v => cases v <;> simp [Tape.extend,Tape.size]
    · rw [next,Store.work_replace_other _ _ _ _ h]
  | move h d => exact Nat.le_of_eq (next_size s (.move h d) rfl i).symm
  | put j v => exact Nat.le_of_eq (next_size s (.put j v) rfl i).symm
  | emit v => rfl

end Atom

namespace Instruction

theorem size_mono (a : Instruction r) (s : Store r) (i : Fin r) :
    (s.work i).size ≤ ((a.next s).store.work i).size := by
  cases a with
  | act a => exact a.size_mono s i
  | jumpIf => rfl

end Instruction

namespace Machine

theorem step_next {m : Machine r} {s t : State r} {out : List Bool}
    (h : m.step s = some (out,t)) : ∃ a : Instruction r,
      m.get? s.pc = some a ∧ a.next s.store = t := by
  cases he : m.get? s.pc with
  | none => simp [step,he] at h
  | some a =>
    refine ⟨a,rfl,?_⟩
    simpa [step,he] using congrArg (Option.map Prod.snd) h

theorem Path.size_mono {m : Machine r} {s t : State r} {out : List Bool}
    (h : m.Path s out t) (i : Fin r) : (s.store.work i).size ≤ (t.store.work i).size := by
  induction h with
  | nil => exact Nat.le_refl _
  | cons h _ ih =>
    obtain ⟨a,_,he⟩ := step_next h
    exact (he ▸ a.size_mono _ i).trans ih

theorem Path.compare {m : Machine r} {s t u : State r} {x y : List Bool}
    (ha : m.Path s x t) (hb : m.Path s y u) :
    (∃ o, m.Path t o u) ∨ ∃ o, m.Path u o t := by
  induction ha generalizing y u with
  | nil => exact .inl ⟨_,hb⟩
  | cons h hp ih =>
    cases hb with
    | nil => exact .inr ⟨_,.cons h hp⟩
    | cons h' hp' =>
      have hr := Option.some.inj (h.symm.trans h')
      cases hr
      exact ih hp'

theorem Path.halted {m : Machine r} {s t : State r} {x : List Bool}
    (h : m.Path s x t) (hh : m.get? s.pc = none) : t = s := by
  cases h with
  | nil => rfl
  | cons h _ => simp [step,hh] at h

theorem Path.prefix {m : Machine r} {s t u : State r} {x y : List Bool}
    (ha : m.Path s x t) (endAt : m.get? t.pc = none) (hb : m.Path s y u) :
    ∃ o, m.Path u o t := by
  rcases ha.compare hb with ⟨o,he⟩ | he
  · cases he.halted endAt
    exact ⟨[],.nil _⟩
  · exact he

def cells (s : Store r) : ℕ := ∑ i : Fin r, ((s.work i).size+1)

theorem cells_le (s : Store r) (w : ℕ) (h : ∀ i, (s.work i).size ≤ w) :
    cells s ≤ r*(w+1) := by
  unfold cells
  calc
    _ ≤ ∑ _ : Fin r, (w+1) := Finset.sum_le_sum (fun i _ => Nat.succ_le_succ (h i))
    _ = _ := by simp

theorem uniform_prefix {m : Machine r} {s t u : State r} {x y : List Bool} {w : ℕ}
    (ha : m.Path s x t) (endAt : m.get? t.pc = none) (hb : m.Path s y u)
    (hw : ∀ i, (t.store.work i).size ≤ w) : cells u.store ≤ r*(w+1) := by
  obtain ⟨_,h⟩ := ha.prefix endAt hb
  exact cells_le _ _ (fun i => (h.size_mono i).trans (hw i))

end Machine

namespace Macro
open Code CircuitRun CircuitTape

theorem lengthPlusTwo_value (i : Fin r) (bits : List Bool) :
    let t := (Store.start r bits).setHead (.work i) (Tape.start (countInput bits [false,true]))
    Eval (lengthPlusTwo i) (Store.start r bits) [] t ∧
      littleValue (t.work i).bits = bits.length+2 ∧
      ∀ j, (t.work j).size ≤ (bits.length+2).size := by
  refine ⟨lengthPlusTwo_eval i bits, ?_, ?_⟩
  · simp [countInput_spec,littleValue,Nat.add_comm]
  · intro j
    by_cases h : j = i
    · subst j
      simpa [countInput_spec,littleValue,Nat.add_comm] using countInput_fits bits [false,true] (by decide)
    · simp [Store.setHead,Store.work_replace_other _ _ _ _ h,Store.start]

theorem lengthPlusTwo_prefix (i : Fin r) (bits : List Bool) (out : List Bool) (u : State r)
    (h : (lengthPlusTwo i).compile.Path ⟨0,Store.start r bits⟩ out u) :
    Machine.cells u.store ≤ r*((bits.length+2).size+1) := by
  obtain ⟨ha,_,hw⟩ := lengthPlusTwo_value i bits
  exact Machine.uniform_prefix ha.compiled (List.get?_eq_none.mpr (by simp [Code.compile])) h hw

end Macro
end Grid.Closed
