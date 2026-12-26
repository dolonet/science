import Mathlib.Data.List.Basic
import Mathlib.Logic.Function.Basic

/-! Read-only and work heads have an explicit position. An empty right part
is the right end marker. The empty left part identifies the first cell.
Only a work-tape extension at the right marker can allocate a cell. -/
namespace Grid.Closed

structure Tape where
  left : List Bool
  right : List Bool
  deriving DecidableEq, Repr

namespace Tape

def start (bits : List Bool) : Tape := ⟨[],bits⟩
def size (t : Tape) := t.left.length + t.right.length
def bits (t : Tape) := t.left.reverse ++ t.right

def first (t : Tape) : Bool := t.left.isEmpty
def endmark (t : Tape) : Bool := t.right.isEmpty
def bit (t : Tape) : Bool := t.right.headD false

def rightStep (t : Tape) : Tape :=
  match t.right with
  | [] => t
  | b::q => ⟨b::t.left,q⟩

def leftStep (t : Tape) : Tape :=
  match t.left with
  | [] => t
  | b::q => ⟨q,b::t.right⟩

def put (t : Tape) (b : Bool) : Tape :=
  match t.right with
  | [] => t
  | _::q => ⟨t.left,b::q⟩

def extend (t : Tape) : Tape :=
  match t.right with
  | [] => ⟨t.left,[false]⟩
  | _::_ => t

@[simp] theorem start_size (l : List Bool) : (start l).size = l.length := by simp [start,size]
@[simp] theorem start_bits (l : List Bool) : (start l).bits = l := rfl
@[simp] theorem size_bits (t : Tape) : t.bits.length = t.size := by
  simp [bits,size]

@[simp] theorem right_size (t : Tape) : t.rightStep.size = t.size := by
  cases t with | mk a b => cases b <;> simp [rightStep,size,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem left_size (t : Tape) : t.leftStep.size = t.size := by
  cases t with | mk a b => cases a <;> simp [leftStep,size,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm]

@[simp] theorem put_size (t : Tape) (b : Bool) : (t.put b).size = t.size := by
  cases t with | mk a c => cases c <;> rfl

@[simp] theorem right_bits (t : Tape) : t.rightStep.bits = t.bits := by
  cases t with | mk a b => cases b <;> simp [rightStep,bits,List.reverse_cons,List.append_assoc]

@[simp] theorem left_bits (t : Tape) : t.leftStep.bits = t.bits := by
  cases t with | mk a b => cases a <;> simp [leftStep,bits,List.reverse_cons,List.append_assoc]

theorem extend_bound (t : Tape) : t.extend.size ≤ t.size+1 := by
  cases t with | mk a b => cases b <;> simp [extend,size]

theorem left_inverse (t : Tape) (h : t.endmark = false) : t.rightStep.leftStep = t := by
  cases t with | mk a b => cases b <;> simp_all [endmark,rightStep,leftStep]

theorem right_inverse (t : Tape) (h : t.first = false) : t.leftStep.rightStep = t := by
  cases t with | mk a b => cases a <;> simp_all [first,rightStep,leftStep]

end Tape

structure Store (r : ℕ) where
  source : Tape
  work : Fin r → Tape

namespace Store

def start (r : ℕ) (x : List Bool) : Store r := ⟨Tape.start x,fun _ => Tape.start []⟩
def replace (s : Store r) (i : Fin r) (t : Tape) : Store r := ⟨s.source,Function.update s.work i t⟩

@[simp] theorem work_replace (s : Store r) (i : Fin r) (t : Tape) : (s.replace i t).work i = t := by
  simp [replace]

@[simp] theorem work_replace_other (s : Store r) (i j : Fin r) (t : Tape) (h : j ≠ i) :
    (s.replace i t).work j = s.work j := by simp [replace,h]

end Store
end Grid.Closed
