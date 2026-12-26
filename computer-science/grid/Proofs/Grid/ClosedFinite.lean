import Grid.ClosedSuffix

/-! Read-local finite control for the compiled tables. The marked first
cell gives the left boundary in the tape alphabet. Blank is the first
unallocated cell. A transition reads only scanned symbols and moves
each head by at most one cell. -/
namespace Grid.Closed
open Code Machine

inductive Symbol
  | vacant (first : Bool)
  | digit (first bit : Bool)
  deriving DecidableEq, Repr

def Tape.symbol (t : Tape) : Symbol :=
  match t.right with
  | [] => .vacant t.first
  | b::_ => .digit t.first b

def Symbol.first : Symbol → Bool
  | .vacant b | .digit b _ => b

def Symbol.endmark : Symbol → Bool
  | .vacant _ => true
  | _ => false

def Symbol.bit : Symbol → Bool
  | .digit _ b => b
  | _ => false

@[simp] theorem Tape.symbol_first (t : Tape) : t.symbol.first = t.first := by
  cases h : t.right <;> simp [Tape.symbol,Symbol.first,h]
@[simp] theorem Tape.symbol_endmark (t : Tape) : t.symbol.endmark = t.endmark := by
  cases h : t.right <;> simp [Tape.symbol,Symbol.endmark,Tape.endmark,h]
@[simp] theorem Tape.symbol_bit (t : Tape) : t.symbol.bit = t.bit := by
  cases h : t.right <;> simp [Tape.symbol,Symbol.bit,Tape.bit,h]

def Test.observe (read : Head r → Symbol) : Test r → Bool
  | .first h => (read h).first
  | .endmark h => (read h).endmark
  | .bit h => (read h).bit
  | .not a => !(a.observe read)
  | .and a b => a.observe read && b.observe read

theorem Test.observe_exact (s : Store r) (b : Test r) :
    b.observe (fun h => (h.get s).symbol) = b.eval s := by
  induction b <;> simp [observe,eval, *]

inductive Effect (r : ℕ)
  | stay
  | move (head : Head r) (direction : Side)
  | write (slot : Fin r) (bit : Bool)
  deriving Repr

def Effect.run (s : Store r) : Effect r → Store r
  | .stay => s
  | .move h d => (Atom.move h d).next s
  | .write i b => s.replace i (((s.work i).extend).put b)

/-- The selected action depends on the scanned symbols only. If a digit
exists it can be overwritten, and if a blank exists it can be extended. -/
def Atom.scanned (rd : Head r → Symbol) : Atom r → Effect r
  | .move h d => if (match d with | .left => (rd h).first | .right => (rd h).endmark) then .stay else .move h d
  | .put i b => if (rd (.work i)).endmark then .stay else .write i b
  | .extend i => if (rd (.work i)).endmark then .write i false else .stay
  | .emit _ => .stay

theorem Atom.scanned_exact (s : Store r) (a : Atom r) :
    (a.scanned (fun h => (h.get s).symbol)).run s = a.next s := by
  cases a with
  | move h d =>
    cases h with
    | input =>
      cases hs : s.source with
      | mk l v => cases d <;> cases l <;> cases v <;>
          simp [scanned,Head.get,hs,Effect.run,Atom.next,Side.move,Tape.first,Tape.endmark,Tape.leftStep,Tape.rightStep]
          <;> cases s <;> simp_all
    | work i =>
      cases hs : s.work i with
      | mk l v =>
        cases d <;> cases l <;> cases v <;>
          simp [scanned,Head.get,hs,Effect.run,Atom.next,Side.move,Tape.first,Tape.endmark,Tape.leftStep,Tape.rightStep]
          <;> rw [← hs] <;> exact (Store.setHead_self s (.work i)).symm
  | put i b =>
    cases hs : s.work i with
    | mk l v =>
      cases v <;> simp [scanned,Head.get,hs,Effect.run,Atom.next,Tape.endmark,Tape.put,Tape.extend]
      change s = s.setHead (.work i) ⟨l,[]⟩
      rw [← hs]
      exact (Store.setHead_self s (.work i)).symm
  | extend i =>
    cases hs : s.work i with
    | mk l v =>
      cases v <;> simp [scanned,Head.get,hs,Effect.run,Atom.next,Tape.endmark,Tape.put,Tape.extend]
      change s = s.setHead (.work i) ⟨l, _⟩
      rw [← hs]
      exact (Store.setHead_self s (.work i)).symm
  | emit _ => rfl

structure LocalCommand (r n : ℕ) where
  next : Fin n
  effect : Effect r
  emit : Option Bool

structure FiniteMachine (r n : ℕ) where
  start : Fin n
  transition : Fin n → (Head r → Symbol) → Option (LocalCommand r n)

def Instruction.checked (n : ℕ) (read : Head r → Symbol) : Instruction r → Option (LocalCommand r n)
  | .act a k => if h : k < n then some ⟨⟨k,h⟩,a.scanned read,a.output.head?⟩ else none
  | .jumpIf b y z =>
    let k := if b.observe read then y else z
    if h : k < n then some ⟨⟨k,h⟩,.stay,none⟩ else none

def Code.finiteMachine (p : Code r) : FiniteMachine r (p.length+1) where
  start := ⟨0,Nat.succ_pos _⟩
  transition q read := (p.compile.get? q.val).bind (Instruction.checked _ read)

def FiniteMachine.step (m : FiniteMachine r n) (q : Fin n) (s : Store r) : Option (List Bool × State r) := do
  let cmd ← m.transition q (fun h => (h.get s).symbol)
  return (cmd.emit.toList,⟨cmd.next.val,cmd.effect.run s⟩)

theorem Instruction.checked_exact (op : Instruction r) (s : Store r) {n : ℕ}
    (h : (op.next s).pc < n) :
    ((op.checked n (fun h => (h.get s).symbol)).map (fun c => (c.emit.toList,⟨c.next.val,c.effect.run s⟩))) =
      some (op.output,op.next s) := by
  cases op with
  | act a k =>
    change k < n at h
    simp only [checked,dif_pos h,Option.map,Atom.scanned_exact,Instruction.next,Instruction.output]
    cases a <;> rfl
  | jumpIf b y z =>
    simp only [checked,Test.observe_exact,Instruction.next,Instruction.output]
    have he : (if b.eval s then y else z) < n := h
    rw [dif_pos he]
    rfl

theorem Code.finite_step (p : Code r) (q : Fin (p.length+1)) (s : Store r) :
    p.finiteMachine.step q s = p.compile.step ⟨q.val,s⟩ := by
  cases h : p.compile.get? q.val with
  | none => simp [FiniteMachine.step,finiteMachine,Machine.step,h]
  | some op =>
    have hm := List.get?_mem h
    have hb := p.assemble_between (le_refl 0) (by simp : 0+p.length ≤ p.length)
      (Nat.zero_le p.length) (le_refl p.length) _ hm _ (op.next_label s)
    have hx := op.checked_exact s (Nat.lt_succ.mpr hb.2)
    simp only [FiniteMachine.step,finiteMachine,Machine.step,h,Option.some_bind]
    cases ho : op.checked (p.length+1) (fun h => (h.get s).symbol) with
    | none => simp [ho] at hx
    | some c => simpa [ho] using hx

end Grid.Closed
