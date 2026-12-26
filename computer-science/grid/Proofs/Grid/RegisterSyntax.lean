import Grid.CircuitRunSize

/-! Expressions on a fixed number of scalar registers, with read-only
input and an optional read-only auxiliary bit vector. The loop bound
and the accumulator ceiling are evaluated before a loop starts. -/
namespace Grid.Register
variable {ι κ : Type}

abbrev Bits := List Bool

structure Store where
  input : Bits
  slot : ℕ → ℕ
  vector : Bits

abbrev Context (ι : Type) := ι → Store

def Store.push (s : Store) (v : ℕ) : Store :=
  {s with slot := fun j => Nat.casesOn j v s.slot}

inductive Op
  | plus | minus | times | quot | rem | eq | le | lt | largest | smallest

def Op.run : Op → ℕ → ℕ → ℕ
  | .plus => Nat.add
  | .minus => Nat.sub
  | .times => Nat.mul
  | .quot => Nat.div
  | .rem => Nat.mod
  | .eq => fun u v => (decide (u = v)).toNat
  | .le => fun u v => (decide (u ≤ v)).toNat
  | .lt => fun u v => (decide (u < v)).toNat
  | .largest => max
  | .smallest => min

inductive Expr
  | lit (v : ℕ)
  | slot (i : ℕ)
  | length
  | input (i : Expr)
  | peek (i : Expr)
  | digits (i : Expr)
  | op (a : Op) (l r : Expr)
  | branch (c yes no : Expr)
  | loop (count cap start body : Expr)

def iterate (f : ℕ → ℕ → ℕ) (start : ℕ) : ℕ → ℕ
  | 0 => start
  | n+1 => f n (iterate f start n)

def bit (x : Bits) (i : ℕ) := (x.get? i).getD false

def Expr.eval : Expr → Store → ℕ
  | .lit v,_ => v
  | .slot i,s => s.slot i
  | .length,s => s.input.length
  | .input p,s => (bit s.input (p.eval s)).toNat
  | .peek p,s => (bit s.vector (p.eval s)).toNat
  | .digits p,s => CircuitRun.binarySize (p.eval s)
  | .op a p q,s => a.run (p.eval s) (q.eval s)
  | .branch c p q,s => if c.eval s = 1 then p.eval s else q.eval s
  | .loop n b a p,s => iterate
      (fun i z => min (b.eval s) (p.eval ((s.push i).push z))) (a.eval s) (n.eval s)

def Have (C : Context ι) (f : ι → ℕ) : Prop :=
  ∃ p : Expr, ∀ i, p.eval (C i) = f i

def Test (C : Context ι) (f : ι → Bool) : Prop := Have C (fun i => (f i).toNat)

end Grid.Register
