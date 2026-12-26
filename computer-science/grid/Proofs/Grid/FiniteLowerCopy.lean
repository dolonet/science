import Grid.FiniteLowerMoves

/-! Copy a complete stack by two explicit passes. The first reverses
the input into scratch. The second pushes every scratch symbol onto
both destinations and exhausts the scratch stack. -/
namespace Grid.FiniteLower
open ApproxRun GreedyRun.Control
open GreedyRun.Stacks (Op Trace State)
open Block (Run state)
variable {k : ℕ}

namespace TreeTracks

abbrev DuplicateLabel := Unit ⊕ (Symbol ⊕ Symbol)
def pull : DuplicateLabel := .inl ()
def putFirst (s : Symbol) : DuplicateLabel := .inr (.inl s)
def putSecond (s : Symbol) : DuplicateLabel := .inr (.inr s)

def duplicateStep (r : TreeTracks k) : Block k (Option Unit) where
  Label := DuplicateLabel
  labels := inferInstance
  entry := pull
  next := fun x _ => match x with
    | .inl _ => .pop r.src (fun | none => .inr (some ()) | some v => .inl (putFirst v))
    | .inr (.inl v) => .push r.dest v (.inl (putSecond v))
    | .inr (.inr v) => .push r.depth v (.inr none)

def duplicate (r : TreeTracks k) : Block k Unit := r.duplicateStep.cycle

theorem duplicate_run (r : TreeTracks k) (s : Ports k) (xs ys zs : List Symbol) :
    r.duplicate.Run (3*xs.length+1) (r.bank s xs ys zs) ()
      (r.bank s [] (xs.reverse++ys) (xs.reverse++zs)) := by
  induction xs generalizing ys zs with
  | nil =>
    apply Block.cycle_stop
    simpa only [src_bank,src_write,List.length_nil,Nat.mul_zero,Nat.zero_add,List.head?_nil,List.tail_nil,
      List.reverse_nil,List.nil_append] using
      r.duplicateStep.one_pop (r.bank s [] ys zs) pull r.src
        (fun | none => .inr (some ()) | some x => .inl (putFirst x)) rfl
  | cons a t ih =>
    have H := r.duplicateStep.one_pop (r.bank s (a::t) ys zs) pull r.src
      (fun | none => .inr (some ()) | some x => .inl (putFirst x)) rfl
    simp only [src_bank,src_write,List.head?_cons,List.tail_cons] at H
    have I := r.duplicateStep.one_push (r.bank s t ys zs) (putFirst a) r.dest a (.inl (putSecond a)) rfl
    simp only [dest_bank,dest_write] at I
    have J := r.duplicateStep.one_push (r.bank s t (a::ys) zs) (putSecond a) r.depth a (.inr none) rfl
    simp only [depth_bank,depth_write] at J
    have T : r.duplicateStep.Run 3 (r.bank s (a::t) ys zs) none (r.bank s t (a::ys) (a::zs)) :=
      (H.append I).append J
    rw [show 3*(a::t).length+1 = 3+(3*t.length+1) by simp; omega]
    simpa only [duplicate,List.reverse_cons,List.append_assoc,List.singleton_append] using
      Block.cycle_more _ T (ih (a::ys) (a::zs))

def clone (r : TreeTracks k) : Block k Unit :=
  (Block.flip r.dest r.src).sequence r.duplicate

theorem clone_run (r : TreeTracks k) (s : Ports k) (xs ys : List Symbol) :
    r.clone.Run (5*xs.length+2) (r.bank s [] xs ys) () (r.bank s [] xs (xs++ys)) := by
  have H := Block.flip_run r.src_dest.symm (r.bank s [] xs ys)
  simp only [src_bank,dest_bank,dest_write,src_write,List.append_nil] at H
  have I := r.duplicate_run s xs.reverse [] ys
  simp only [List.reverse_reverse,List.append_nil,List.length_reverse] at I
  rw [show 5*xs.length+2 = (2*xs.length+1)+(3*xs.length+1) by omega]
  exact Block.sequence_run _ _ H I

end TreeTracks

end Grid.FiniteLower
