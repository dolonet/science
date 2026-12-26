import Grid.GreedyRunVirtual
import Mathlib.Algebra.BigOperators.Fin

/-! Finite-control transducers with a read-only input, one writable
work tape, and a write-only binary output. The work alphabet is
an explicit parameter until the binary tape compiler. -/
namespace Grid.GreedyRun.Control
open ApproxRun

class FiniteCode (α : Type) where
  count : ℕ
  code : α ≃ Fin count

instance (n : ℕ) : FiniteCode (Fin n) := ⟨n,Equiv.refl _⟩

instance : FiniteCode Unit := ⟨1,⟨fun _ => 0,fun _ => (),fun ⟨⟩ => rfl,fun x => Subsingleton.elim _ x⟩⟩

instance : FiniteCode Bool := ⟨2,⟨fun b => ⟨b.toNat,by cases b <;> decide⟩,
  fun i => i.val = 1,
  by intro b; cases b <;> rfl,
  by intro i; fin_cases i <;> rfl⟩⟩

instance {α β} [a : FiniteCode α] [b : FiniteCode β] : FiniteCode (α ⊕ β) :=
  ⟨a.count+b.count,(Equiv.sumCongr a.code b.code).trans finSumFinEquiv⟩

instance {α β} [a : FiniteCode α] [b : FiniteCode β] : FiniteCode (α × β) :=
  ⟨a.count*b.count,(Equiv.prodCongr a.code b.code).trans finProdFinEquiv⟩

instance {α} [a : FiniteCode α] : FiniteCode (Option α) :=
  let e : Option α ≃ Unit ⊕ α := ⟨fun | none => .inl () | some x => .inr x,
    fun | .inl _ => none | .inr x => some x,
    fun x => by cases x <;> rfl,
    by rintro (⟨⟩|x) <;> rfl⟩
  ⟨1+a.count,e.trans FiniteCode.code⟩

instance {α} [a : FiniteCode α] (n : ℕ) : FiniteCode (Fin n → α) :=
  ⟨a.count^n,((Equiv.refl (Fin n)).arrowCongr a.code).trans finFunctionFinEquiv⟩

instance : FiniteCode Mark := ⟨3,⟨fun | .blank => 0 | .zero => 1 | .one => 2,
  fun z => match z.val with | 0 => .blank | 1 => .zero | _ => .one,
  by intro z; cases z <;> rfl,
  by intro z; fin_cases z <;> rfl⟩⟩

instance : FiniteCode Move := ⟨3,⟨fun | .stay => 0 | .left => 1 | .right => 2,
  fun z => match z.val with | 0 => .stay | 1 => .left | _ => .right,
  by intro z; cases z <;> rfl,
  by intro z; fin_cases z <;> rfl⟩⟩

instance : FiniteCode Virtual.Zone := ⟨6,⟨
  fun | .before => 0 | .lowEven => 1 | .lowOdd => 2 | .highEven => 3 | .highOdd => 4 | .after => 5,
  fun z => match z.val with
    | 0 => .before | 1 => .lowEven | 2 => .lowOdd | 3 => .highEven | 4 => .highOdd | _ => .after,
  by intro z; cases z <;> rfl,
  by intro z; fin_cases z <;> rfl⟩⟩

structure Tape (α : Type) where
  left : List α
  cell : α
  right : List α

def Tape.move (blank : α) (t : Tape α) : Move → Tape α
  | .stay => t
  | .left => ⟨t.left.tail,t.left.headD blank,t.cell::t.right⟩
  | .right => ⟨t.cell::t.left,t.right.headD blank,t.right.tail⟩

def Tape.ofHead (h : Head) : Tape Mark := ⟨h.left,h.cell,h.right⟩
def Tape.toHead (t : Tape Mark) : Head := ⟨t.left,t.cell,t.right⟩

def Tape.empty (blank : α) : Tape α := ⟨[],blank,[]⟩

@[simp] theorem Tape.head_move (t : Tape Mark) (mv : Move) :
    (t.move .blank mv).toHead = t.toHead.move mv := by cases mv <;> rfl

structure Command (S Γ : Type) where
  next : S
  inputMove : Move
  symbol : Γ
  workMove : Move
  emit : Option Bool

structure Machine (S Γ : Type) where
  start : S
  blank : Γ
  halt : S → Bool
  command : S → Mark → Γ → Command S Γ

structure Config (S Γ : Type) where
  control : S
  input : Head
  work : Tape Γ
  out : List Bool

def Config.push (emit : Option Bool) (out : List Bool) :=
  match emit with | none => out | some b => b::out

def Machine.step (M : Machine S Γ) (s : Config S Γ) : Config S Γ :=
  let a := M.command s.control s.input.cell s.work.cell
  ⟨a.next,s.input.move a.inputMove,(Tape.move M.blank {s.work with cell := a.symbol} a.workMove),
    Config.push a.emit s.out⟩

def Machine.init (M : Machine S Γ) (bits : List Bool) : Config S Γ :=
  ⟨M.start,Head.readInput bits,Tape.empty M.blank,[]⟩

def Machine.simulate (M : Machine S Γ) : ℕ → Config S Γ → Option (List Bool)
  | 0,s => if M.halt s.control then some s.out.reverse else none
  | k+1,s => if M.halt s.control then some s.out.reverse else M.simulate k (M.step s)

inductive Steps (M : Machine S Γ) : ℕ → Config S Γ → Config S Γ → Prop
  | nil (s) : Steps M 0 s s
  | cons {k s t} (h : M.halt s.control = false)
      (tail : Steps M k (M.step s) t) : Steps M (k+1) s t

namespace Steps
variable {M : Machine S Γ} {a b k : ℕ} {s t u : Config S Γ}

theorem append (h : Steps M a s t) (h' : Steps M b t u) : Steps M (a+b) s u := by
  induction h with
  | nil => simpa only [Nat.zero_add] using h'
  | cons hn _ ih => rw [Nat.succ_add]; exact .cons hn (ih h')

theorem single (h : M.halt s.control = false) : Steps M 1 s (M.step s) :=
  .cons h (.nil _)

theorem result (h : Steps M k s t) (ht : M.halt t.control = true) (slack : ℕ) :
    M.simulate (k+slack) s = some t.out.reverse := by
  induction h with
  | nil => cases slack <;> simp [Machine.simulate,ht]
  | cons hn _ ih => simpa only [Nat.succ_add,Machine.simulate,hn,Bool.false_eq_true,if_false] using ih ht

end Steps

variable [c : FiniteCode S]

def Machine.toBit (M : Machine S Mark) : BitMachine :=
  ⟨c.count,c.code M.start,fun q => M.halt (c.code.symm q),fun q i w =>
    let a := M.command (c.code.symm q) i w
    ⟨c.code a.next,a.inputMove,a.workMove,a.symbol,a.emit⟩⟩

def Machine.encodeConfig (M : Machine S Mark) (s : Config S Mark) : Execution M.toBit :=
  ⟨c.code s.control,s.input,s.work.toHead,s.out⟩

@[simp] theorem Machine.toBit_halt (M : Machine S Mark) (s : Config S Mark) :
    M.toBit.halt (M.encodeConfig s).state = M.halt s.control := by
  simp [toBit,encodeConfig]

@[simp] theorem Machine.toBit_step (M : Machine S Mark) (h : M.blank = .blank) (s : Config S Mark) :
    M.toBit.step (M.encodeConfig s) = M.encodeConfig (M.step s) := by
  simp only [BitMachine.step,toBit,encodeConfig,Equiv.symm_apply_apply,step,h,Tape.head_move]
  rfl

theorem Machine.toBit_init (M : Machine S Mark) (h : M.blank = .blank) (bits : List Bool) :
    M.toBit.initial bits = M.encodeConfig (M.init bits) := by
  simp [toBit,BitMachine.initial,encodeConfig,init,Tape.empty,Tape.toHead,h]

theorem Machine.toBit_simulate (M : Machine S Mark) (h : M.blank = .blank)
    (k : ℕ) (s : Config S Mark) : M.toBit.simulate k (M.encodeConfig s) = M.simulate k s := by
  induction k generalizing s with
  | zero => simp [BitMachine.simulate,Machine.simulate,encodeConfig,toBit]
  | succ k ih =>
    rw [BitMachine.simulate,Machine.simulate,toBit_halt]
    split
    · rfl
    · rw [toBit_step M h,ih]

end Grid.GreedyRun.Control
