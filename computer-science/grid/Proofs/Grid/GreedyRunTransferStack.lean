import Grid.GreedyRunStackCompose
import Grid.GreedyRunCapture

/-! Transfer a finite register to another stack one element at a time.
Each element can also emit a bit. The word is reversed at the
receiving stack and is written in order to the output port. -/
namespace Grid.GreedyRun.TransferStack
open ApproxRun Control
open Capture (Memory tracks)
open Stacks (Trace)

structure Action where
  copy : Mark → Mark
  emit : Mark → Option Bool

abbrev Label := Fin 4 × Mark

def start : Label := (0,.blank)
def finish : Label := (3,.blank)
def deliver (v : Mark) : Label := (1,v)
def write (v : Mark) : Label := (2,v)

def machine (r s : Fin tracks) (A : Action) : Stacks.Machine Label Mark tracks where
  start := start
  halt q := q.1.val == 3
  command q _ := match q.1.val with
    | 0 => .pop r (fun x => match x with | none => finish | some x => deliver x)
    | 1 => .push s (A.copy q.2) (write q.2)
    | 2 => .act start .stay (A.emit q.2)
    | _ => .act finish .stay none

def mem (r s : Fin tracks) (saved : Memory) (xs ys : List Mark) : Memory :=
  Function.update (Function.update saved r xs) s ys

def frame (r s : Fin tracks) (saved : Memory) (h : Head) (out : List Bool) (q : Label)
    (xs ys : List Mark) : Stacks.State Label Mark tracks := ⟨q,h,mem r s saved xs ys,out⟩

@[simp] theorem mem_left (r s : Fin tracks) (h : r ≠ s) (saved : Memory) (xs ys : List Mark) :
    mem r s saved xs ys r = xs := by simp [mem,h]

@[simp] theorem mem_right (r s : Fin tracks) (saved : Memory) (xs ys : List Mark) :
    mem r s saved xs ys s = ys := by simp [mem]

theorem update_left (r s : Fin tracks) (h : r ≠ s) (saved : Memory) (xs ys zs : List Mark) :
    Function.update (mem r s saved xs ys) r zs = mem r s saved zs ys := by
  funext i
  by_cases a : i = r
  · subst i; simp [mem,h]
  · simp [mem,Function.update,a]

theorem update_right (r s : Fin tracks) (saved : Memory) (xs ys zs : List Mark) :
    Function.update (mem r s saved xs ys) s zs = mem r s saved xs zs := by
  funext i
  by_cases a : i = s <;> simp [mem,Function.update,a]

theorem carry_trace (r s : Fin tracks) (H : r ≠ s) (A : Action) (saved : Memory)
    (h : Head) (out : List Bool) (xs ys : List Mark) :
    Trace (machine r s A) (3*xs.length+1) (frame r s saved h out start xs ys)
      (frame r s saved h ((xs.filterMap A.emit).reverse++out) finish [] ((xs.map A.copy).reverse++ys)) := by
  induction xs generalizing ys out with
  | nil =>
    have he : (machine r s A).step (frame r s saved h out start [] ys) =
        frame r s saved h out finish [] ys := by
      simp only [Stacks.Machine.step,machine,frame,start,mem_left r s H,List.head?_nil,List.tail_nil,
        update_left r s H]
    simpa only [List.length_nil,Nat.mul_zero,Nat.zero_add,List.filterMap_nil,List.reverse_nil,List.nil_append,
      List.map_nil,← he] using (Trace.single (M:=machine r s A) (s:=frame r s saved h out start [] ys) rfl)
  | cons x xs ih =>
    let t₁ := frame r s saved h out (deliver x) xs ys
    let t₂ := frame r s saved h out (write x) xs (A.copy x::ys)
    let t₃ := frame r s saved h (Config.push (A.emit x) out) start xs (A.copy x::ys)
    have e₁ : (machine r s A).step (frame r s saved h out start (x::xs) ys) = t₁ := by
      simp only [Stacks.Machine.step,machine,frame,start,mem_left r s H,List.head?_cons,List.tail_cons,
        update_left r s H,t₁]
    have e₂ : (machine r s A).step t₁ = t₂ := by
      simp only [Stacks.Machine.step,machine,frame,t₁,deliver,mem_right,update_right,t₂]
    have e₃ : (machine r s A).step t₂ = t₃ := rfl
    have h₁ : Trace (machine r s A) 1 _ t₁ := by rw [← e₁]; exact .single rfl
    have h₂ : Trace (machine r s A) 1 t₁ t₂ := by rw [← e₂]; exact .single rfl
    have h₃ : Trace (machine r s A) 1 t₂ t₃ := by rw [← e₃]; exact .single rfl
    have ht := ((h₁.append h₂).append h₃).append (ih (Config.push (A.emit x) out) (A.copy x::ys))
    rw [show 3*(x::xs).length+1 = 1+1+1+(3*xs.length+1) by simp; omega]
    cases e : A.emit x <;>
      simpa only [List.filterMap_cons,e,Option.toList,Config.push,List.reverse_cons,List.reverse_append,
        List.append_assoc,List.map_cons,List.singleton_append,List.nil_append] using ht

theorem mem_id (r s : Fin tracks) (mem' : Memory) : mem r s mem' (mem' r) (mem' s) = mem' := by
  simp only [mem,Function.update_eq_self]

theorem transfer_actual (r s : Fin tracks) (H : r ≠ s) (A : Action) (mem' : Memory)
    (h : Head) (out : List Bool) :
    Trace (machine r s A) (3*(mem' r).length+1) ⟨start,h,mem',out⟩
      ⟨finish,h,mem r s mem' [] (((mem' r).map A.copy).reverse++mem' s),
        ((mem' r).filterMap A.emit).reverse++out⟩ := by
  simpa only [frame,mem_id] using carry_trace r s H A mem' h out (mem' r) (mem' s)

def silent : Action := ⟨id,fun _ => none⟩
def clock : Action := ⟨id,fun _ => some true⟩
def bitOf : Mark → Bool | .one => true | _ => false

def echo : Action := ⟨id,fun x => some (bitOf x)⟩
def zeroEcho : Action := ⟨fun _ => .zero,fun x => some (bitOf x)⟩
def zeroSilent : Action := ⟨fun _ => .zero,fun _ => none⟩

end Grid.GreedyRun.TransferStack
