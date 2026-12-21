import RawCircuit
import WitnessClasses
import WordArrayBuild

namespace Andreev.Unroll

/-- A relative instruction of a fixed block. Port values are supplied
by the surrounding network and local addresses point strictly backwards. -/
inductive Instruction (A : Type) (j : ℕ) where
  | constant (b : Bool)
  | port (a : A)
  | binary (l r : Fin j) (op : Bool → Bool → Bool)

variable {A : Type} {j g n r : ℕ}

def Instruction.eval (u : A → Bool) (v : ℕ → Bool) : Instruction A j → Bool
  | .constant b => b
  | .port a => u a
  | .binary l r op => op (v l.val) (v r.val)

abbrev Block (A : Type) (g : ℕ) := (i : Fin g) → Instruction A i.val

def Realizes (B : Block A g) (f : (A → Bool) → Bool) : Prop :=
  ∀ (u : A → Bool) (v : ℕ → Bool),
    (∀ i : Fin g, v i.val = (B i).eval u v) → v (g-1) = f u

/-- Addresses below n are the input bits, n is a constant false, and
n+1+i points to the output of block i. -/
structure Program (A : Type) (n r : ℕ) where
  ports : (t : Fin r) → A → Fin (n+1+t.val)
  table : Fin r → (A → Bool) → Bool

def sourceValue (b : Fin n → Bool) (z : ℕ → Bool) (i : ℕ) : Bool :=
  if h : i < n then b ⟨i,h⟩ else if i = n then false else z (i-(n+1))

def Program.Agrees (p : Program A n r) (b : Fin n → Bool) (z : ℕ → Bool) : Prop :=
  ∀ t : Fin r, z t.val = p.table t (fun a => sourceValue b z (p.ports t a).val)

#print axioms Instruction.eval
#print axioms Realizes
#print axioms Program.Agrees

end Andreev.Unroll
