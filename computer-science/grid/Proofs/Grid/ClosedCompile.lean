import Grid.ClosedMachine

/-! Compile structured control to a finite table. A loop's body returns
by a static backwards jump and does not allocate continuation frames. -/
namespace Grid.Closed

namespace Code

def length : Code r → ℕ
  | .skip => 0
  | .atom _ => 1
  | .seq p q => p.length+q.length
  | .branch _ p q => 1+p.length+q.length
  | .repeatWhile _ p => 1+p.length

def entry (p : Code r) (first stop : ℕ) : ℕ := if p.length = 0 then stop else first

@[simp] theorem entry_skip (first stop : ℕ) : entry (.skip : Code r) first stop = stop := rfl
@[simp] theorem entry_atom (a : Atom r) (first stop : ℕ) : (.atom a : Code r).entry first stop = first := rfl
@[simp] theorem entry_branch (b : Test r) (p q : Code r) (first stop : ℕ) :
    (.branch b p q : Code r).entry first stop = first := by simp [entry,length]
@[simp] theorem entry_repeat (b : Test r) (p : Code r) (first stop : ℕ) :
    (.repeatWhile b p : Code r).entry first stop = first := by simp [entry,length]

theorem entry_seq (p q : Code r) (f z : ℕ) :
    (.seq p q : Code r).entry f z = p.entry f (q.entry (f+p.length) z) := by
  by_cases hp : p.length = 0 <;> by_cases hq : q.length = 0 <;> simp [entry,length,hp,hq]

def assemble : Code r → ℕ → ℕ → Machine r
  | .skip,_,_ => []
  | .atom a,_,z => [.act a z]
  | .seq p q,f,z =>
    p.assemble f (q.entry (f+p.length) z) ++ q.assemble (f+p.length) z
  | .branch b p q,f,z =>
    [.jumpIf b (p.entry (f+1) z) (q.entry (f+1+p.length) z)] ++
      (p.assemble (f+1) z ++ q.assemble (f+1+p.length) z)
  | .repeatWhile b p,f,z =>
    [.jumpIf b (p.entry (f+1) f) z] ++ p.assemble (f+1) f

@[simp] theorem assemble_length (p : Code r) (f z : ℕ) : (p.assemble f z).length = p.length := by
  induction p generalizing f z <;> simp [assemble,length,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm, *]

private theorem all_append (p q : Machine r) :
    (p++q).all Instruction.noExtend = (p.all Instruction.noExtend && q.all Instruction.noExtend) := by
  induction p with
  | nil => rfl
  | cons a t ih => simp only [List.cons_append,List.all_cons,ih,Bool.and_assoc]

theorem assemble_noExtend (p : Code r) (f z : ℕ) :
    (p.assemble f z).all Instruction.noExtend = p.noExtend := by
  induction p generalizing f z <;> simp [assemble,Instruction.noExtend,noExtend,all_append, *]

def compile (p : Code r) : Machine r := p.assemble 0 p.length

end Code

namespace Machine

def Segment (m sub : Machine r) (f : ℕ) : Prop :=
  ∀ j, j < sub.length → m.get? (f+j) = sub.get? j

theorem Segment.self (m : Machine r) : Segment m m 0 := by intro j _; simp

theorem Segment.left {m p q : Machine r} {f : ℕ} (h : Segment m (p++q) f) : Segment m p f := by
  intro j hj
  rw [h j (by simp; omega),List.get?_append hj]

theorem Segment.right {m p q : Machine r} {f : ℕ} (h : Segment m (p++q) f) : Segment m q (f+p.length) := by
  intro j hj
  rw [Nat.add_assoc,h (p.length+j) (by simp; omega),List.get?_append_right (by omega)]
  congr 1; omega

theorem Segment.at_zero {m l : Machine r} {f : ℕ} {a : Instruction r}
    (h : Segment m (a::l) f) : m.get? f = some a := by
  simpa only [Nat.add_zero,List.get?_cons_zero] using h 0 (by simp)

theorem act_path {m : Machine r} {f z : ℕ} {a : Atom r} {s : Store r}
    (h : m.get? f = some (.act a z)) : Path m ⟨f,s⟩ a.output ⟨z,a.next s⟩ :=
  Path.one (by simp [step,h,Instruction.next,Instruction.output])

theorem branch_path {m : Machine r} {f y n : ℕ} {b : Test r} {s : Store r}
    (h : m.get? f = some (.jumpIf b y n)) :
    Path m ⟨f,s⟩ [] ⟨if b.eval s then y else n,s⟩ :=
  Path.one (by simp [step,h,Instruction.next,Instruction.output])

end Machine

namespace Code
open Machine

theorem Eval.path {p : Code r} {s t : Store r} {bits : List Bool} (h : Eval p s bits t)
    {m : Machine r} {f z : ℕ} (place : Segment m (p.assemble f z) f) :
    Path m ⟨p.entry f z,s⟩ bits ⟨z,t⟩ := by
  induction h generalizing f z with
  | skip => exact .nil _
  | atom a s => exact act_path (place.at_zero (a := .act a z))
  | @seq p q s t u x y _ _ ip iq =>
    rw [entry_seq]
    have hp := place.left
    have hq := place.right
    rw [assemble_length] at hq
    exact (ip hp).trans (iq hq)
  | @yes b p q s t x ht _ ih =>
    have ht' := branch_path (s := s) place.at_zero
    simp only [ht,if_pos rfl] at ht'
    have hp := place.right.left
    simp only [List.length_singleton] at hp
    simpa only [entry_branch,List.nil_append] using ht'.trans (ih hp)
  | @no b p q s t x ht _ ih =>
    have ht' := branch_path (s := s) place.at_zero
    simp only [ht,Bool.false_eq_true,if_false] at ht'
    have hq := place.right.right
    simp only [List.length_singleton,assemble_length] at hq
    simpa only [entry_branch,List.nil_append] using ht'.trans (ih hq)
  | @stop b p s ht =>
    have ht' := branch_path (s := s) place.at_zero
    simpa only [ht,Bool.false_eq_true,if_false,entry_repeat] using ht'
  | @again b p s t u x y ht _ _ ih ip =>
    have ht' := branch_path (s := s) place.at_zero
    simp only [ht,if_pos rfl] at ht'
    have hp := place.right
    simp only [List.length_singleton] at hp
    simpa only [entry_repeat,List.nil_append] using ht'.trans ((ih hp).trans (by simpa only [entry_repeat] using ip place))

theorem Eval.compiled {p : Code r} {s t : Store r} {bits : List Bool} (h : Eval p s bits t) :
    Path p.compile ⟨0,s⟩ bits ⟨p.length,t⟩ := by
  have hw := h.path (Segment.self p.compile)
  have he : p.entry 0 p.length = 0 := by unfold entry; split <;> omega
  rwa [he] at hw

theorem Eval.run_compiled {p : Code r} {s t : Store r} {bits : List Bool} (h : Eval p s bits t) :
    ∃ k, p.compile.run k ⟨0,s⟩ = some (bits,⟨p.length,t⟩) := by
  apply h.compiled.run
  exact List.get?_eq_none.mpr (by simp [compile])

end Code
end Grid.Closed
