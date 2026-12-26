import Grid.FiniteLowerBlocks

/-! A compiled subprogram may use any distinct group of physical stacks.
Its instructions preserve every track outside that group. -/
namespace Grid.FiniteLower
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State Machine)
variable {k l : ℕ} {A S : Type}

def Memory.write (m : Memory k) (i : Fin k) (xs : List Symbol) : Memory k := Function.update m i xs

@[simp] theorem Memory.write_same (m : Memory k) (i : Fin k) (xs : List Symbol) :
    m.write i xs i = xs := Function.update_same ..

theorem Memory.write_other (m : Memory k) {i j : Fin k} (h : j ≠ i) (xs : List Symbol) :
    m.write i xs j = m j := Function.update_noteq h ..

@[simp] theorem Memory.write_self (m : Memory k) (i : Fin k) : m.write i (m i) = m :=
  Function.update_eq_self ..

@[simp] theorem Memory.write_twice (m : Memory k) (i : Fin k) (xs ys : List Symbol) :
    (m.write i xs).write i ys = m.write i ys := by
  ext j
  by_cases h : j = i
  · subst j; simp
  · simp [Memory.write_other,h]

theorem Memory.write_swap (m : Memory k) {i j : Fin k} (h : i ≠ j) (xs ys : List Symbol) :
    (m.write i xs).write j ys = (m.write j ys).write i xs := by
  ext a
  by_cases hi : a = i
  · subst a; simp [Memory.write_other,h]
  · by_cases hj : a = j
    · subst a; simp [Memory.write_other,h.symm]
    · simp [Memory.write_other,hi,hj]

def Ports.write (s : Ports k) (i : Fin k) (xs : List Symbol) : Ports k :=
  { s with stack := s.stack.write i xs }

@[simp] theorem Ports.write_self (s : Ports k) (i : Fin k) : s.write i (s.stack i) = s := by
  simp [Ports.write]

@[simp] theorem Ports.write_twice (s : Ports k) (i : Fin k) (xs ys : List Symbol) :
    (s.write i xs).write i ys = s.write i ys := by simp [Ports.write]

theorem Ports.write_swap (s : Ports k) {i j : Fin k} (h : i ≠ j) (xs ys : List Symbol) :
    (s.write i xs).write j ys = (s.write j ys).write i xs := by
  simp [Ports.write,Memory.write_swap _ h]

def Op.embed (f : Fin k ↪ Fin l) : Op S Symbol k → Op S Symbol l
  | .act q mv b => .act q mv b
  | .push j x q => .push (f j) x q
  | .pop j q => .pop (f j) q

def Block.embed (P : Block k A) (f : Fin k ↪ Fin l) : Block l A :=
  ⟨P.Label,P.labels,P.entry,fun q v => Op.embed f (P.next q v)⟩

def Memory.Agrees (f : Fin k ↪ Fin l) (x : Memory k) (y : Memory l) : Prop :=
  ∀ j, y (f j) = x j

def Memory.Preserves (f : Fin k ↪ Fin l) (x y : Memory l) : Prop :=
  ∀ i, (∀ j, f j ≠ i) → y i = x i

theorem Memory.agrees_write {f : Fin k ↪ Fin l} {x : Memory k} {y : Memory l}
    (h : x.Agrees f y) (i : Fin k) (xs : List Symbol) :
    (x.write i xs).Agrees f (y.write (f i) xs) := by
  intro j
  by_cases e : j = i
  · subst j; simp
  · simpa only [Memory.write_other _ e,Memory.write_other _ (show f j ≠ f i from fun H => e (f.injective H))] using h j

theorem Memory.preserves_write (f : Fin k ↪ Fin l) (y : Memory l) (i : Fin k) (xs : List Symbol) :
    y.Preserves f (y.write (f i) xs) :=
  fun _ h => Memory.write_other _ (Ne.symm (h _)) _

theorem Memory.Preserves.trans {f : Fin k ↪ Fin l} {x y z : Memory l}
    (h : x.Preserves f y) (g : y.Preserves f z) : x.Preserves f z :=
  fun i r => (g i r).trans (h i r)

private def withStack (s : State S Symbol k) (m : Memory l) : State S Symbol l :=
  ⟨s.control,s.input,m,s.out⟩

private theorem embed_step (P : Block k A) (f : Fin k ↪ Fin l) (s : State (P.Label ⊕ A) Symbol k)
    (y : Memory l) (H : Memory.Agrees f s.stack y) :
    ∃ z, (P.embed f).machine.step (withStack s y) = withStack (P.machine.step s) z ∧
      Memory.Agrees f (P.machine.step s).stack z ∧ y.Preserves f z := by
  obtain ⟨q,h,m,o⟩ := s
  cases q with
  | inr e => exact ⟨y,rfl,H,fun _ _ => rfl⟩
  | inl a =>
    cases hq : P.next a h.cell with
    | act b mv t => exact ⟨y,by simp [GreedyRun.Stacks.Machine.step,withStack,Block.embed,Block.machine,hq,Op.embed],
        by simpa [Block.machine,GreedyRun.Stacks.Machine.step,hq] using H,fun _ _ => rfl⟩
    | push j w b =>
      refine ⟨y.write (f j) (w::m j),?_,?_,Memory.preserves_write f y _ _⟩
      · simp [GreedyRun.Stacks.Machine.step,withStack,Block.embed,Block.machine,hq,Op.embed,Memory.write,H j]
      · simpa [Block.machine,GreedyRun.Stacks.Machine.step,hq,Memory.write] using Memory.agrees_write H j (w::m j)
    | pop j b =>
      refine ⟨y.write (f j) (m j).tail,?_,?_,Memory.preserves_write f y _ _⟩
      · simp [GreedyRun.Stacks.Machine.step,withStack,Block.embed,Block.machine,hq,Op.embed,Memory.write,H j]
      · simpa [Block.machine,GreedyRun.Stacks.Machine.step,hq,Memory.write] using Memory.agrees_write H j (m j).tail

private theorem embed_trace (P : Block k A) (f : Fin k ↪ Fin l)
    {n : ℕ} {u v : State (P.Label ⊕ A) Symbol k} (h : Trace P.machine n u v)
    (y : Memory l) (H : Memory.Agrees f u.stack y) :
    ∃ z, Trace (P.embed f).machine n (withStack u y) (withStack v z) ∧
      Memory.Agrees f v.stack z ∧ y.Preserves f z := by
  induction h generalizing y with
  | nil => exact ⟨y,.nil _,H,fun _ _ => rfl⟩
  | @cons n u v hq _ ih =>
    obtain ⟨z,hz,hA,hP⟩ := embed_step P f u y H
    obtain ⟨w,hw,hB,hQ⟩ := ih z hA
    have H' : (P.embed f).machine.halt (withStack u y).control = false := by
      cases hE : u.control
      · simp [Block.machine,withStack,hE]
      · simp [Block.machine,hE] at hq
    refine ⟨w,.cons H' ?_,hB,hP.trans hQ⟩
    rwa [hz]

theorem Block.embed_run (P : Block k A) (f : Fin k ↪ Fin l)
    {n : ℕ} {s t : Ports k} {o : A} (h : P.Run n s o t)
    (y : Memory l) (H : Memory.Agrees f s.stack y) :
    ∃ z, (P.embed f).Run n ⟨s.input,y,s.output⟩ o ⟨t.input,z,t.output⟩ ∧
      t.stack.Agrees f z ∧ y.Preserves f z := embed_trace P f h y H

end Grid.FiniteLower
