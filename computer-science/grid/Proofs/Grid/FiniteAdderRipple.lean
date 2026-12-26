import Grid.FiniteAdderArithmetic
import Grid.FiniteLowerFrame

/-! A finite ripple block reads one digit from each operand and
stores one result digit in reverse order. Only its three designated
stacks can change, and the final finite flag distinguishes borrow. -/
namespace Grid.FiniteAdder
open FiniteLower ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace)

def symbols (v : List Bool) : List Symbol := v.map Symbol.digit

theorem symbols_tail (v : List Bool) : (symbols v).tail = symbols v.tail := by
  cases v <;> rfl

theorem symbols_reverse (v : List Bool) : symbols v.reverse = (symbols v).reverse :=
  List.map_reverse ..

structure Registers (k : ℕ) where
  left : Fin k
  right : Fin k
  dest : Fin k
  lr : left ≠ right
  ld : left ≠ dest
  rd : right ≠ dest

namespace Registers
variable {k : ℕ} (R : Registers k)

def load (s : Ports k) (a b : List Bool) (v : List Symbol) : Ports k :=
  ((s.write R.left (symbols a)).write R.right (symbols b)).write R.dest v

@[simp] theorem left_load (s : Ports k) (a b : List Bool) (v : List Symbol) :
    (R.load s a b v).stack R.left = symbols a := by
  simp [load,Ports.write,Memory.write_other,R.lr,R.ld]

@[simp] theorem right_load (s : Ports k) (a b : List Bool) (v : List Symbol) :
    (R.load s a b v).stack R.right = symbols b := by
  simp [load,Ports.write,Memory.write_other,R.rd]

@[simp] theorem dest_load (s : Ports k) (a b : List Bool) (v : List Symbol) :
    (R.load s a b v).stack R.dest = v := by
  simp [load,Ports.write]

theorem write_left (s : Ports k) (a b c : List Bool) (v : List Symbol) :
    (R.load s a b v).write R.left (symbols c) = R.load s c b v := by
  unfold load
  rw [Ports.write_swap ((s.write R.left (symbols a)).write R.right (symbols b)) R.ld.symm,
    Ports.write_swap (s.write R.left (symbols a)) R.lr.symm,Ports.write_twice]

theorem write_right (s : Ports k) (a b c : List Bool) (v : List Symbol) :
    (R.load s a b v).write R.right (symbols c) = R.load s a c v := by
  unfold load
  rw [Ports.write_swap ((s.write R.left (symbols a)).write R.right (symbols b)) R.rd.symm,
    Ports.write_twice]

theorem write_dest (s : Ports k) (a b : List Bool) (v v' : List Symbol) :
    (R.load s a b v).write R.dest v' = R.load s a b v' := by
  simp only [load,Ports.write_twice]

end Registers

namespace Ripple
abbrev Label := (Bool ⊕ (Bool × Option Symbol)) ⊕ (Bool × Bool)

def start (carry : Bool) : Label := .inl (.inl carry)
def second (carry : Bool) (a : Option Symbol) : Label := .inl (.inr (carry,a))
def store (p : Bool × Bool) : Label := .inr p

def readDigit : Option Symbol → Bool
  | some .one => true
  | _ => false

theorem read_symbols (a : List Bool) : readDigit (symbols a).head? = a.headD false := by
  rcases a with _|⟨(_|_),a⟩ <;> rfl

def acceptPair (kind : RippleKind) (carry : Bool) (a b : Option Symbol) : Label ⊕ Bool :=
  match a,b with
  | none,none => .inr carry
  | _,_ => .inl (store (kind.step (readDigit a) (readDigit b) carry))

def block {k : ℕ} (R : Registers k) (kind : RippleKind) (carry : Bool) : Block k Bool :=
  ⟨Label,inferInstance,start carry,fun q _ => match q with
    | .inl (.inl c) => .pop R.left (fun a => .inl (second c a))
    | .inl (.inr (c,a)) => .pop R.right (acceptPair kind c a)
    | .inr (v,c) => .push R.dest (Symbol.digit v) (.inl (start c))⟩

variable {k : ℕ} (R : Registers k) (kind : RippleKind)

theorem read_two (entry c : Bool) (s : Ports k) (a b : List Bool) (v : List Symbol) :
    Trace (block R kind entry).machine 2 (Block.state (.inl (start c)) (R.load s a b v))
      (Block.state (acceptPair kind c (symbols a).head? (symbols b).head?)
        (R.load s a.tail b.tail v)) := by
  let M := (block R kind entry).machine
  let t := Block.state (.inl (second c (symbols a).head?) : Label ⊕ Bool) (R.load s a.tail b v)
  have he : M.step (Block.state (.inl (start c)) (R.load s a b v)) = t := by
    have H := R.write_left s a b a.tail v
    simp only [M,block,Block.machine,Block.state,GreedyRun.Stacks.Machine.step,start,
      Registers.left_load,symbols_tail,t]
    exact congrArg (Block.state (.inl (second c (symbols a).head?) : Label ⊕ Bool)) H
  have he' : M.step t = Block.state (acceptPair kind c (symbols a).head? (symbols b).head?)
      (R.load s a.tail b.tail v) := by
    have H := R.write_right s a.tail b b.tail v
    simp only [M,block,Block.machine,Block.state,GreedyRun.Stacks.Machine.step,second,
      Registers.right_load,symbols_tail,t]
    exact congrArg (Block.state (acceptPair kind c (symbols a).head? (symbols b).head?)) H
  have H : Trace M 1 _ t := by rw [← he]; exact .single rfl
  have H' : Trace M 1 t (Block.state (acceptPair kind c (symbols a).head? (symbols b).head?)
      (R.load s a.tail b.tail v)) := by rw [← he']; exact .single rfl
  exact H.append H'

theorem emit_digit (entry : Bool) (d : Bool × Bool) (s : Ports k) (a b : List Bool) (v : List Symbol) :
    Trace (block R kind entry).machine 1 (Block.state (.inl (store d)) (R.load s a b v))
      (Block.state (.inl (start d.2)) (R.load s a b (Symbol.digit d.1::v))) := by
  have E : (block R kind entry).machine.step (Block.state (.inl (store d)) (R.load s a b v)) =
      Block.state (.inl (start d.2)) (R.load s a b (Symbol.digit d.1::v)) := by
    have H := R.write_dest s a b v (Symbol.digit d.1::v)
    simp only [block,Block.machine,Block.state,GreedyRun.Stacks.Machine.step,store,Registers.dest_load]
    exact congrArg (Block.state (.inl (start d.2) : Label ⊕ Bool)) H
  rw [← E]
  exact .single rfl

theorem accept_digits (c : Bool) (a b : List Bool) :
    acceptPair kind c (symbols a).head? (symbols b).head? =
      if a = [] ∧ b = [] then .inr c
      else .inl (store (kind.step (a.headD false) (b.headD false) c)) := by
  rcases a with _|⟨(_|_),a⟩ <;> rcases b with _|⟨(_|_),b⟩ <;> rfl

theorem trace (entry c : Bool) (s : Ports k) (a b : List Bool) (v : List Symbol) :
    let out := ripple kind c a b
    ∃ n ≤ 3*(a.length+b.length)+2, Trace (block R kind entry).machine n
      (Block.state (.inl (start c)) (R.load s a b v))
      (Block.state (.inr out.flag) (R.load s [] [] ((symbols out.digits).reverse++v))) := by
  by_cases H : a = [] ∧ b = []
  · obtain ⟨rfl,rfl⟩ := H
    rw [ripple,dif_pos (show ([] : List Bool) = [] ∧ ([] : List Bool) = [] from ⟨rfl,rfl⟩)]
    exact ⟨2,le_rfl,read_two R kind entry c s [] [] v⟩
  · let d := kind.step (a.headD false) (b.headD false) c
    let out := ripple kind d.2 a.tail b.tail
    have h₀ := read_two R kind entry c s a b v
    rw [accept_digits kind,if_neg H] at h₀
    have h₁ := emit_digit R kind entry d s a.tail b.tail v
    obtain ⟨n,hn,h₃⟩ := trace entry d.2 s a.tail b.tail (Symbol.digit d.1::v)
    have hlen := tails_lt a b H
    rw [ripple,dif_neg H]
    refine ⟨2+1+n,by omega,?_⟩
    change Trace (block R kind entry).machine (2+1+n) _
      (Block.state (.inr out.flag) (R.load s [] [] ((symbols (d.1::out.digits)).reverse++v)))
    have he : (symbols (d.1::out.digits)).reverse++v =
        (symbols out.digits).reverse++Symbol.digit d.1::v := by
      simp only [symbols,List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    rw [he]
    exact (h₀.append h₁).append h₃
termination_by a.length+b.length
decreasing_by exact tails_lt a b H

theorem run (c : Bool) (s : Ports k) (a b : List Bool) (v : List Symbol) :
    let out := ripple kind c a b
    ∃ n ≤ 3*(a.length+b.length)+2,
      (block R kind c).Run n (R.load s a b v) out.flag
        (R.load s [] [] ((symbols out.digits).reverse++v)) :=
  trace R kind c c s a b v

end Ripple
end Grid.FiniteAdder
