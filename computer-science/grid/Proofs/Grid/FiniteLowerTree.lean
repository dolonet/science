import Grid.FiniteLowerBalanced
import Grid.FiniteLowerFrame

/-! Move the first complete value using explicit stack instructions.
The nesting counter occupies a third stack, with one marker per open
interior bracket. A closing bracket at depth zero terminates the scan. -/
namespace Grid.FiniteLower
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State)
variable {k : ℕ}

namespace Block

theorem cycle_continue {A : Type} (P : Block k (Option A)) {n : ℕ} {u v : Ports k}
    (h : P.Run n u none v) :
    Trace P.cycle.machine n (state (.inl P.cycle.entry) u) (state (.inl P.cycle.entry) v) := by
  let f : P.Label ⊕ Option A → P.cycle.Label ⊕ A
    | .inl c => .inl c
    | .inr none => .inl P.entry
    | .inr (some a) => .inr a
  exact h.map P.cycle.machine f (by rintro (q|e) v he <;> first | exact ⟨rfl,rfl⟩ | cases he)

theorem one_pop {A : Type} (P : Block k A) (s : Ports k) (q : P.Label) (i : Fin k)
    (f : Option Symbol → P.Label ⊕ A)
    (h : P.next q s.input.cell = .pop i f) :
    Trace P.machine 1 (state (.inl q) s)
      (state (f (s.stack i).head?) (s.write i (s.stack i).tail)) := by
  have E : P.machine.step (state (.inl q) s) =
      state (f (s.stack i).head?) (s.write i (s.stack i).tail) := by
    simp [GreedyRun.Stacks.Machine.step,Block.machine,state,h,Ports.write,Memory.write]
  rw [← E]
  exact .single rfl

theorem one_push {A : Type} (P : Block k A) (s : Ports k) (q : P.Label) (i : Fin k) (x : Symbol)
    (t : P.Label ⊕ A) (h : P.next q s.input.cell = .push i x t) :
    Trace P.machine 1 (state (.inl q) s) (state t (s.write i (x::s.stack i))) := by
  have E : P.machine.step (state (.inl q) s) = state t (s.write i (x::s.stack i)) := by
    simp [GreedyRun.Stacks.Machine.step,Block.machine,state,h,Ports.write,Memory.write]
  rw [← E]
  exact .single rfl

end Block

open Block (Run state)

structure TreeTracks (k : ℕ) where
  src : Fin k
  dest : Fin k
  depth : Fin k
  src_dest : src ≠ dest
  src_depth : src ≠ depth
  dest_depth : dest ≠ depth

namespace TreeTracks

def bank (r : TreeTracks k) (s : Ports k) (xs ys ds : List Symbol) : Ports k :=
  ((s.write r.src xs).write r.dest ys).write r.depth ds

@[simp] theorem src_bank (r : TreeTracks k) (s : Ports k) (xs ys ds : List Symbol) :
    (r.bank s xs ys ds).stack r.src = xs := by
  simp [bank,Ports.write,Memory.write_other,r.src_depth,r.src_dest]

@[simp] theorem dest_bank (r : TreeTracks k) (s : Ports k) (xs ys ds : List Symbol) :
    (r.bank s xs ys ds).stack r.dest = ys := by
  simp [bank,Ports.write,Memory.write_other,r.dest_depth]

@[simp] theorem depth_bank (r : TreeTracks k) (s : Ports k) (xs ys ds : List Symbol) :
    (r.bank s xs ys ds).stack r.depth = ds := by simp [bank,Ports.write]

@[simp] theorem src_write (r : TreeTracks k) (s : Ports k) (xs ys ds zs : List Symbol) :
    (r.bank s xs ys ds).write r.src zs = r.bank s zs ys ds := by
  simp only [bank,Ports.write_swap _ r.src_depth.symm ds zs,
    Ports.write_swap _ r.src_dest.symm ys zs,Ports.write_twice]

@[simp] theorem dest_write (r : TreeTracks k) (s : Ports k) (xs ys ds zs : List Symbol) :
    (r.bank s xs ys ds).write r.dest zs = r.bank s xs zs ds := by
  simp only [bank,Ports.write_swap _ r.dest_depth.symm ds zs,Ports.write_twice]

@[simp] theorem depth_write (r : TreeTracks k) (s : Ports k) (xs ys ds zs : List Symbol) :
    (r.bank s xs ys ds).write r.depth zs = r.bank s xs ys zs := by simp [bank]

@[simp] theorem bank_id (r : TreeTracks k) (s : Ports k) :
    r.bank s (s.stack r.src) (s.stack r.dest) (s.stack r.depth) = s := by simp [bank]

abbrev ScanLabel := Unit ⊕ (Symbol ⊕ (Symbol × Bool))

def read : ScanLabel := .inl ()
def process (x : Symbol) : ScanLabel := .inr (.inl x)
def save (x : Symbol) (final : Bool) : ScanLabel := .inr (.inr (x,final))

def scanStep (r : TreeTracks k) : Block k (Option Unit) where
  Label := ScanLabel
  labels := inferInstance
  entry := read
  next := fun q _ => match q with
    | .inl _ => .pop r.src (fun | none => .inr (some ()) | some x => .inl (process x))
    | .inr (.inl .openTree) => .push r.depth .zero (.inl (save .openTree false))
    | .inr (.inl .closeTree) => .pop r.depth (fun v => .inl (save .closeTree v.isNone))
    | .inr (.inl x) => .push r.dest x (.inr none)
    | .inr (.inr (x,last)) => .push r.dest x (.inr (if last then some () else none))

def scan (r : TreeTracks k) := r.scanStep.cycle

private theorem first (r : TreeTracks k) (s : Ports k) (x : Symbol) (xs ys ds : List Symbol) :
    Trace r.scanStep.machine 1 (state (.inl read) (r.bank s (x::xs) ys ds))
      (state (.inl (process x)) (r.bank s xs ys ds)) := by
  simpa only [src_bank,List.head?_cons,List.tail_cons,src_write] using r.scanStep.one_pop
    (r.bank s (x::xs) ys ds) read r.src (fun | none => .inr (some ()) | some x => .inl (process x)) rfl

private theorem push_open (r : TreeTracks k) (s : Ports k) (xs ys ds : List Symbol) :
    r.scanStep.Run 3 (r.bank s (.openTree::xs) ys ds) none (r.bank s xs (.openTree::ys) (.zero::ds)) := by
  have H := r.first s .openTree xs ys ds
  have h₁ := r.scanStep.one_push (r.bank s xs ys ds) (process .openTree) r.depth .zero
    (.inl (save .openTree false)) rfl
  have h₂ := r.scanStep.one_push (r.bank s xs ys (.zero::ds)) (save .openTree false) r.dest .openTree (.inr none) rfl
  simp only [depth_bank,depth_write] at h₁
  simp only [dest_bank,dest_write] at h₂
  exact (H.append h₁).append h₂

private theorem push_digit (r : TreeTracks k) (s : Ports k) (b : Bool) (xs ys ds : List Symbol) :
    r.scanStep.Run 2 (r.bank s (Symbol.digit b::xs) ys ds) none (r.bank s xs (Symbol.digit b::ys) ds) := by
  have H := r.first s (Symbol.digit b) xs ys ds
  have eqn : r.scanStep.next (process (Symbol.digit b)) (r.bank s xs ys ds).input.cell =
      .push r.dest (Symbol.digit b) (.inr none) := by cases b <;> rfl
  have G := r.scanStep.one_push (r.bank s xs ys ds) (process (Symbol.digit b)) r.dest (Symbol.digit b) (.inr none) eqn
  simp only [dest_bank,dest_write] at G
  exact H.append G

private theorem push_close (r : TreeTracks k) (s : Ports k) (xs ys ds : List Symbol) :
    r.scanStep.Run 3 (r.bank s (.closeTree::xs) ys ds) (if ds.isEmpty then some () else none)
      (r.bank s xs (.closeTree::ys) ds.tail) := by
  have H := r.first s .closeTree xs ys ds
  have h₁ := r.scanStep.one_pop (r.bank s xs ys ds) (process .closeTree) r.depth
    (fun v => .inl (save .closeTree v.isNone)) rfl
  have h₂ := r.scanStep.one_push (r.bank s xs ys ds.tail) (save .closeTree ds.head?.isNone) r.dest .closeTree
    (.inr (if ds.head?.isNone then some () else none)) rfl
  have he : ds.head?.isNone = ds.isEmpty := by cases ds <;> rfl
  simp only [depth_bank,depth_write] at h₁
  simp only [dest_bank,dest_write] at h₂
  simpa only [he] using (H.append h₁).append h₂

private def clock : List Symbol → ℕ
  | [] => 0
  | .openTree::t | .closeTree::t => 3+clock t
  | _::t => 2+clock t

private theorem clock_append (l t : List Symbol) : clock (l++t) = clock l+clock t := by
  induction l with
  | nil => simp [clock]
  | cons a t' ih => cases a <;> simp [clock,ih,Nat.add_assoc]

private theorem clock_le (l : List Symbol) : clock l ≤ 3*l.length := by
  induction l with
  | nil => decide
  | cons a t ih => cases a <;> simp [clock] <;> omega

theorem scan_inside (r : TreeTracks k) (s : Ports k) {w : List Symbol} (h : Balanced w)
    (xs ys ds : List Symbol) :
    Trace r.scan.machine (clock w)
      (state (.inl read) (r.bank s (w++xs) ys ds))
      (state (.inl read) (r.bank s xs (w.reverse++ys) ds)) := by
  induction h generalizing xs ys ds with
  | nil => exact .nil _
  | @digit b w _ ih =>
    have H := Block.cycle_continue r.scanStep (r.push_digit s b (w++xs) ys ds)
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,List.cons_append,
      show clock (Symbol.digit b::w) = 2+clock w by cases b <;> rfl] using
      H.append (ih xs (Symbol.digit b::ys) ds)
  | @tree u v _ _ ihu ihv =>
    have H := Block.cycle_continue r.scanStep (r.push_open s (u++(.closeTree::v++xs)) ys ds)
    have h₁ := ihu (.closeTree::v++xs) (.openTree::ys) (.zero::ds)
    have h₂ : r.scanStep.Run 3 (r.bank s (.closeTree::v++xs) (u.reverse++(.openTree::ys)) (.zero::ds)) none
        (r.bank s (v++xs) (.closeTree::u.reverse++(.openTree::ys)) ds) :=
      r.push_close s (v++xs) (u.reverse++(.openTree::ys)) (.zero::ds)
    have J := Block.cycle_continue r.scanStep h₂
    have h₃ := ihv xs (.closeTree::u.reverse++(.openTree::ys)) ds
    have HH := ((H.append h₁).append J).append h₃
    rw [show clock (.openTree::u++ .closeTree::v) = 3+(clock u+(3+clock v)) by
      change 3+clock (u++ .closeTree::v) = _
      rw [clock_append,clock]]
    simpa only [List.reverse_cons,List.reverse_append,List.cons_append,List.append_assoc,
      List.singleton_append,List.nil_append,Nat.add_assoc] using HH

def takeReverse (r : TreeTracks k) : Block k Unit :=
  ((Block.pop r.src).sequence (Block.push r.dest .openTree)).sequence r.scan

theorem takeReverse_run (r : TreeTracks k) (s : Ports k) {w : List Symbol} (h : Balanced w)
    (xs ys : List Symbol) :
    ∃ n ≤ 3*(enclose w).length, r.takeReverse.Run n
      (r.bank s (enclose w++xs) ys []) () (r.bank s xs ((enclose w).reverse++ys) []) := by
  let u := r.bank s (enclose w++xs) ys []
  have a := Block.pop_run r.src u
  change (Block.pop r.src).Run 1 u (u.stack r.src).head? (u.write r.src (u.stack r.src).tail) at a
  simp only [u,src_bank,enclose,List.cons_append,List.head?_cons,List.tail_cons,List.append_assoc,
    List.singleton_append,src_write] at a
  let v := r.bank s (w++(.closeTree::xs)) ys []
  have b := Block.push_run r.dest .openTree v
  change (Block.push r.dest .openTree).Run 1 v () (v.write r.dest (.openTree::v.stack r.dest)) at b
  simp only [v,dest_bank,dest_write] at b
  have c := r.scan_inside s h (.closeTree::xs) (.openTree::ys) []
  have d := Block.cycle_stop r.scanStep (r.push_close s xs (w.reverse++(.openTree::ys)) [])
  have e := Block.sequence_run _ _ (Block.sequence_run _ _ a b) (c.append d)
  refine ⟨1+1+(clock w+3),?_,?_⟩
  · have H := clock_le w
    simp only [enclose_length]
    omega
  · simpa only [takeReverse,enclose,List.reverse_cons,List.reverse_append,List.reverse_singleton,
      List.append_assoc,List.singleton_append,List.cons_append,List.nil_append,List.tail_nil] using e

theorem takeReverse_typed {α : Type} (r : TreeTracks k) (s : Ports k) (d : FiniteProgram.Data α)
    (x : α) (xs ys : List Symbol) :
    ∃ n ≤ 3*(encode d x).length, r.takeReverse.Run n
      (r.bank s (encode d x++xs) ys []) () (r.bank s xs ((encode d x).reverse++ys) []) := by
  obtain ⟨w,h,hw⟩ := encode_tree d x
  rw [hw]
  exact r.takeReverse_run s h xs ys

end TreeTracks

end Grid.FiniteLower
