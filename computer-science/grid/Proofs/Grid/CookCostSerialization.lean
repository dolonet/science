import Grid.CookTableauNormalize
import Mathlib.Data.Nat.Bitwise

/-! Concrete inputs and materialized, fixed-width output for Cook–Levin. -/
namespace Grid.Complexity.CookTableau
open ThreeSAT (Clause Formula Sat satisfies)

structure ListedMachine (q a : ℕ) where
  start : Fin q
  accept : Fin q
  blank : Fin a
  instructions : List (Instruction q a)

def ListedMachine.toMachine (P : ListedMachine q a) :
    Machine q a P.instructions.length :=
  ⟨P.start, P.accept, P.blank, P.instructions.get⟩

def inputSymbols (zero one : Fin a) (input : List Bool) : List (Fin a) :=
  input.map fun bit => if bit then one else zero

structure ClauseStream where
  variableCount : ℕ
  clauses : List (Clause variableCount)

def ClauseStream.formula (out : ClauseStream) : Formula out.variableCount out.clauses.length :=
  out.clauses.get

/-- Cache the clause expansion and write its numbered triples in their original order. -/
def numberedStream (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) : ClauseStream :=
  ⟨n+C.length*(W+1), (expand C W h).map (renameTriple (number e C W))⟩

theorem numberedStream_sat (e : α ≃ Fin n) (C : WideCNF α) (W : ℕ)
    (h : ∀ j, (getClause C j).length ≤ W) :
    Sat (numberedStream e C W h).formula ↔ Sat (toThreeSAT e C W h) := by
  constructor
  · rintro ⟨x,hx⟩
    refine ⟨x,fun j => ?_⟩
    let i : Fin (numberedStream e C W h).clauses.length :=
      ⟨j.val, by simp [numberedStream]⟩
    have hh := hx i
    change satisfies x (((expand C W h).map (renameTriple (number e C W))).get i) at hh
    rw [List.get_map] at hh
    exact hh
  · rintro ⟨x,hx⟩
    refine ⟨x,fun i => ?_⟩
    let j : Fin (expand C W h).length :=
      ⟨i.val, by simpa [numberedStream] using i.isLt⟩
    change satisfies x (((expand C W h).map (renameTriple (number e C W))).get i)
    rw [List.get_map]
    exact hx j

def emit (P : ListedMachine q a) (zero one : Fin a) (input : List Bool) (T : ℕ) :
    ClauseStream :=
  let M := P.toMachine.padded
  let symbols := inputSymbols zero one input
  let B := band symbols.length T
  numberedStream (variableNumber q a (P.instructions.length+a) T B)
    (tableau M symbols T) (maxWidth q a (P.instructions.length+a) B)
    (fun j => tableau_width M symbols T _ (List.get_mem _ _ j.isLt))

theorem emit_correct (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    Sat (emit P zero one input T).formula ↔
      ∃ s ≤ T, P.toMachine.acceptsAt (inputSymbols zero one input) s := by
  unfold emit
  exact (numberedStream_sat _ _ _ _).trans (reduceBounded_correct _ _ _)

theorem emit_bounds (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let r := P.instructions.length+a
    let B := band input.length T
    let W := maxWidth q a r B
    (emit P zero one input T).clauses.length ≤ tableauBound q a r T B*(3*W+2) ∧
    (emit P zero one input T).variableCount ≤ baseVariables q a r T B+tableauBound q a r T B*(W+1) := by
  simp only [emit,numberedStream,List.length_map,inputSymbols]
  have hc := reduction_clause_bound P.toMachine.padded (inputSymbols zero one input) T
  have hv := reduction_variable_bound P.toMachine.padded (inputSymbols zero one input) T
  simpa [inputSymbols] using And.intro hc hv

/-- The output payload uses one sign bit followed by the little-endian address.
The external format supplies the two dimensions from the clause stream. -/
def addressWidth (n : ℕ) : ℕ := n.log2+1

def addressBits (w i : ℕ) : List Bool :=
  (List.finRange w).map fun j => i.testBit j.val

def literalBits (l : ThreeSAT.Literal n) : List Bool :=
  l.2 :: addressBits (addressWidth n) l.1.val

def clauseBits (c : Clause n) : List Bool :=
  literalBits c.1 ++ literalBits c.2.1 ++ literalBits c.2.2

def ClauseStream.payload (out : ClauseStream) : List Bool :=
  out.clauses.bind clauseBits

@[simp] theorem addressBits_length (w i : ℕ) : (addressBits w i).length = w := by
  simp [addressBits]

@[simp] theorem clauseBits_length (c : Clause n) :
    (clauseBits c).length = 3*(addressWidth n+1) := by
  simp only [clauseBits,literalBits,List.length_append,List.length_cons,addressBits_length]
  omega

private theorem bind_length_eq (xs : List α) (f : α → List β) (n : ℕ)
    (h : ∀ x ∈ xs, (f x).length = n) :
    (xs.bind f).length = xs.length*n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    change (f x ++ xs.bind f).length = (xs.length+1)*n
    rw [List.length_append,h x (List.mem_cons_self _ _),
      ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),Nat.add_mul,one_mul,Nat.add_comm]

theorem payload_length (out : ClauseStream) :
    out.payload.length = out.clauses.length * (3*(addressWidth out.variableCount+1)) :=
  bind_length_eq out.clauses clauseBits _ fun c _ => clauseBits_length c

theorem payload_bound (P : ListedMachine q a) (zero one : Fin a)
    (input : List Bool) (T : ℕ) :
    let r := P.instructions.length+a
    let B := band input.length T
    let W := maxWidth q a r B
    let C := tableauBound q a r T B
    (emit P zero one input T).payload.length ≤
      C*(3*W+2)*(3*(baseVariables q a r T B+C*(W+1)+2)) := by
  dsimp only
  rw [payload_length]
  have bound := emit_bounds P zero one input T
  dsimp only at bound
  refine Nat.mul_le_mul bound.1 (Nat.mul_le_mul_left 3 ?_)
  unfold addressWidth
  have log := Nat.log2_le_self (emit P zero one input T).variableCount
  omega

end Grid.Complexity.CookTableau
