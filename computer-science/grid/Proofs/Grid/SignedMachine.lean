import Grid.SignedCircuit
import Grid.SignedClauses

/-! A streaming transducer on indexed records. Every output literal has an
address given by a fixed expression in the header, row number, and at most
three input addresses. Control depends only on the finite record tag.
An emitted record may repeat a literal or contain a contradictory pair.
Those are legal in a raw DNF. Its semantics agrees with pruning. -/
namespace Grid.Complexity.Stream
open Finset Guard Row Succinct

inductive Reg
  | m | k | j | a | b | c

abbrev File := Reg → ℕ
def load (m k j a b c : ℕ) : File
  | .m => m
  | .k => k
  | .j => j
  | .a => a
  | .b => b
  | .c => c

inductive Expr
  | zero
  | one
  | read (r : Reg)
  | plus (x y : Expr)

namespace Expr

def eval (f : File) : Expr → ℕ
  | zero => 0
  | one => 1
  | read r => f r
  | plus x y => eval f x + eval f y

def cost : Expr → ℕ
  | zero | one | read _ => 1
  | plus x y => cost x + cost y + 1

/-- A postorder traversal on an integer stack. -/
def execute (f : File) : Expr → List ℕ → List ℕ
  | zero, l => 0 :: l
  | one, l => 1 :: l
  | read r, l => f r :: l
  | plus x y, l =>
    match execute f y (execute f x l) with
    | b :: a :: rest => (a+b) :: rest
    | _ => []

theorem exec_eval (f : File) (e : Expr) (l : List ℕ) :
    execute f e l = eval f e :: l := by
  induction e generalizing l with
  | plus x y hx hy => simp [execute,hx,hy,eval]
  | _ => rfl

def peak : Expr → ℕ
  | zero | one | read _ => 1
  | plus x y => max (peak x) (peak y + 1)

def largest (f : File) : Expr → ℕ
  | zero => 0
  | one => 1
  | read r => f r
  | plus x y => max (max (largest f x) (largest f y)) (eval f x + eval f y)

theorem resources (f : File) {N : ℕ} (hN : 1 ≤ N) (hf : ∀ r, f r ≤ N) (e : Expr) :
    peak e ≤ cost e ∧ largest f e ≤ cost e * N ∧ eval f e ≤ largest f e := by
  induction e with
  | zero => simp [peak,cost,largest,eval]
  | one => simp [peak,cost,largest,eval,hN]
  | read r => simp [peak,cost,largest,eval,hf]
  | plus x y hx hy =>
    simp only [peak,cost,largest,eval,add_mul,one_mul,max_le_iff]
    omega

end Expr

structure Block where
  pos : List Expr
  neg : List Expr

def Block.emit (f : File) (b : Block) : Cube :=
  ⟨(b.pos.map (fun x => idx (x.eval f))).toFinset,
   (b.neg.map (fun x => idx (x.eval f))).toFinset⟩

abbrev Program := List Block

def run (f : File) (p : Program) := (p.map (Block.emit f)).toFinset

/-- Count stack instructions, signed address writes and end markers. -/
def work (p : Program) :=
  (p.map fun b => 1 + ((b.pos ++ b.neg).map (fun e => e.cost+1)).sum).sum

theorem member_bound {α : Type} {a : α} {l : List α} (g : α → ℕ) (h : a ∈ l) :
    g a ≤ (l.map g).sum := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact Nat.le_add_right ..
    · exact (ih h).trans (Nat.le_add_left ..)

theorem program_resources (f : File) {N : ℕ} (hN : 1 ≤ N) (hf : ∀ r, f r ≤ N)
    (p : Program) {b : Block} (hb : b ∈ p) {e : Expr} (he : e ∈ b.pos ++ b.neg) :
    e.peak ≤ work p ∧ e.largest f ≤ work p * N ∧ e.eval f ≤ work p * N := by
  have hw : e.cost ≤ work p := by
    refine le_trans ?_ (member_bound _ hb)
    exact (Nat.le_succ _).trans ((member_bound (fun x : Expr => x.cost+1) he).trans (Nat.le_add_left ..))
  obtain ⟨a,c,d⟩ := e.resources f hN hf
  have h := c.trans (Nat.mul_le_mul_right _ hw)
  exact ⟨a.trans hw,h,d.trans h⟩


open Expr

inductive Tag
  | start | guard | graph | ends
  | gate (dual : Bool) (kind : Fin 4)
  | finish (dual : Bool)
  | clause (p q r : Bool)

def inside (r : Reg) := plus (read r) one
def stop := plus (plus (read .m) (read .k)) (plus one one)
def aux := plus (read .m) (inside .j)

def code : Tag → Program
  | .start => [⟨[stop],[]⟩,⟨[zero],[plus (plus (read .m) (read .k)) one]⟩]
  | .guard => [⟨[inside .j],[zero]⟩]
  | .graph => [⟨[inside .a],[inside .b]⟩]
  | .ends => [⟨[zero],[inside .a]⟩,⟨[inside .b],[stop]⟩]
  | .finish false => [⟨[inside .a],[stop]⟩]
  | .finish true => [⟨[zero],[inside .a]⟩]
  | .gate _ 0 => []
  | .gate false 1 => [⟨[zero],[inside .j]⟩]
  | .gate true 1 => [⟨[inside .j],[stop]⟩]
  | .gate false 2 => [⟨[inside .a,inside .b],[inside .j]⟩]
  | .gate true 2 => [⟨[inside .j],[inside .a,inside .b]⟩]
  | .gate false 3 => [⟨[inside .a],[inside .j]⟩,⟨[inside .b],[inside .j]⟩]
  | .gate true 3 => [⟨[inside .j],[inside .a]⟩,⟨[inside .j],[inside .b]⟩]
  | .clause true true true => [⟨[zero],[inside .a, aux]⟩,⟨[aux],[inside .b,inside .c]⟩]
  | .clause true true false => [⟨[inside .c],[inside .a,inside .b]⟩]
  | .clause true false true => [⟨[inside .b],[inside .a,inside .c]⟩]
  | .clause true false false => [⟨[inside .b,inside .c],[inside .a]⟩]
  | .clause false true true => [⟨[inside .a],[inside .b,inside .c]⟩]
  | .clause false true false => [⟨[inside .a,inside .c],[inside .b]⟩]
  | .clause false false true => [⟨[inside .a,inside .b],[inside .c]⟩]
  | .clause false false false => [⟨[inside .a,inside .b],[aux]⟩,⟨[aux,inside .c],[stop]⟩]

theorem fixed_cost (t : Tag) : work (code t) ≤ 34 := by
  cases t with
  | gate b i => cases b <;> have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
                all_goals rcases this with rfl|rfl|rfl|rfl <;> decide
  | finish b => cases b <;> decide
  | clause p q r => cases p <;> cases q <;> cases r <;> decide
  | _ => decide

def write (t : Tag) (f : File) := run f (code t)

theorem bounded_record {N : ℕ} (hN : 1 ≤ N) (t : Tag) (f : File)
    (hf : ∀ r, f r ≤ N) {b : Block} (hb : b ∈ code t) {e : Expr}
    (he : e ∈ b.pos ++ b.neg) :
    e.peak ≤ 34 ∧ e.largest f ≤ 34 * N ∧ e.eval f ≤ 34 * N := by
  obtain ⟨hp,hl,hv⟩ := program_resources f hN hf _ hb he
  have h := Nat.mul_le_mul_right N (fixed_cost t)
  exact ⟨hp.trans (fixed_cost t),hl.trans h,hv.trans h⟩

end Grid.Complexity.Stream
