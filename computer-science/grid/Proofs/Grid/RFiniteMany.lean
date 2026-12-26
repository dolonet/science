import Grid.RFiniteWitness

/-! ReaderStep.loop visits its numbered calls in descending order.
The finite fold carries the running Boolean and the actual remaining
witness; it never restarts the witness for a later call. -/
namespace Grid.Register.RFinite
open FiniteProgram Physical
open FiniteProgram.Realized
open Scan (Engine Fold)
variable {α : Type} [Data α] {e : Engine}

def callContext (C : Context α) (count : Expr) (x : α × ℕ) :=
  (C x.1).push (min x.2 (count.eval (C x.1)))

theorem callContext_bound {C : Context α} {count : Expr} (H : ContextBound C) :
    ContextBound (callContext C count) :=
  (H.comp fst).push (((scalar count C H).comp fst).cap snd)

private theorem assoc (f : Fold) (a b c : Bool) :
    Physical.combine (ReaderStep.every f) (Physical.combine (ReaderStep.every f) a b) c =
      Physical.combine (ReaderStep.every f) a (Physical.combine (ReaderStep.every f) b c) := by
  cases f <;> cases a <;> cases b <;> cases c <;> rfl

private theorem neutral (f : Fold) (a : Bool) :
    Physical.combine (ReaderStep.every f) (ReaderStep.every f) a = a := by
  cases f <;> cases a <;> rfl

private theorem rightNeutral (f : Fold) (a : Bool) :
    Physical.combine (ReaderStep.every f) a (ReaderStep.every f) = a := by
  cases f <;> cases a <;> rfl

def tick (f : Fold) (p : Procedure e) (C : Context α) (count : Expr)
    (z : (α × Bits) × ℕ × (Bool × Bits)) : Bool × Bits :=
  let v := p.eval (callContext C count (z.1.1,z.2.1)) z.2.2.2
  (Physical.combine (ReaderStep.every f) z.2.2.1 v.1,v.2)

private theorem tick_fold (f : Fold) (p : Procedure e) (C : Context α) (count : Expr)
    (x : α) (n : ℕ) (hn : n ≤ count.eval (C x)) (a : Bool) (w : Bits) :
    ((List.range n).reverse).foldl (fun u i => tick f p C count ((x,w),i,u)) (a,w) =
      let z := ReaderStep.loop f (fun i : Fin (count.eval (C x)) => p.eval ((C x).push i.val)) n hn w
      (Physical.combine (ReaderStep.every f) a z.1,z.2) := by
  have inv (n : ℕ) (hn : n ≤ count.eval (C x)) (a : Bool) (w w₀ : Bits) :
      ((List.range n).reverse).foldl (fun u i => tick f p C count ((x,w₀),i,u)) (a,w) =
        let z := ReaderStep.loop f (fun i : Fin (count.eval (C x)) => p.eval ((C x).push i.val)) n hn w
        (Physical.combine (ReaderStep.every f) a z.1,z.2) := by
    induction n generalizing a w with
    | zero => simp [ReaderStep.loop,ReaderStep.bit,rightNeutral]
    | succ n ih =>
      rw [List.range_succ,List.reverse_append,List.reverse_singleton,List.foldl_append,
        List.foldl_cons,List.foldl_nil]
      have he : tick f p C count ((x,w₀),n,(a,w)) =
          (Physical.combine (ReaderStep.every f) a (p.eval ((C x).push n) w).1,
            (p.eval ((C x).push n) w).2) := by
        unfold tick callContext
        rw [min_eq_left ((Nat.le_succ n).trans hn)]
      rw [he,ih (Nat.le_of_succ_le hn)]
      simp only [ReaderStep.loop,ReaderStep.join,assoc]
  exact inv n hn a w w

theorem many_code (f : Fold) (n : Expr) (p : Procedure e) (C : Context α) (H : ContextBound C)
    (hp : Realized (fun z : (α × ℕ) × Bits => p.eval (callContext C n z.1) z.2)) :
    Realized (fun z : α × Bits => (Procedure.many f n p).eval (C z.1) z.2) := by
  let T := (α × Bits) × ℕ × (Bool × Bits)
  have he : Realized (fun z : T => p.eval (callContext C n (z.1.1,z.2.1)) z.2.2.2) :=
    hp.comp ((fst.left.pair snd.left).pair snd.right.right)
  have ht : Realized (tick f p C n) :=
    (combine_code (ReaderStep.every f) snd.right.left he.left).pair he.right
  have Hinc : Increments (tick f p C n) 0 0 := by
    intro x j s
    have H := suffix p (callContext C n (x.1,j)) s.2
    cases s with
    | mk a w =>
      simp only [tick,pair_width,bit_width,bits_width,zero_mul,Nat.add_zero]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left 2 H) 1
  apply ((((scalar n C H).comp fst).range.reverse).fold
    ((const (ReaderStep.every f)).pair snd) ht Hinc).congr
  rintro ⟨x,w⟩
  rw [tick_fold f p C n x _ le_rfl]
  simp only [Procedure.eval,neutral]

end Grid.Register.RFinite
