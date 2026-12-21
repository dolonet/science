import WordBasic
import WordLoop

namespace Andreev.Bit

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]

/-- The state consists of the remaining unary count, the original
environment and the evolving payload, all tagged as separate words. -/
def counted (n : ℕ) (x : List A) (y : List B) : List (Unit ⊕ A ⊕ B) :=
  wordPair (marks n) (wordPair x y)

@[simp] theorem counted_length (n : ℕ) (x : List A) (y : List B) :
    (counted n x y).length = n + (x.length + y.length) := by simp [counted]

/-- Insert the continue or stop marker, computed from the unary counter
at the start of the input. The first non-counter symbol ends the counter. -/
private def countStart : Bool → Unit ⊕ A → Bool × List (Bool ⊕ Unit ⊕ A)
  | true, x => (false, [.inl x.isLeft,.inr x])
  | false, x => (false, [.inr x])

private def countEnd (b : Bool) : List (Bool ⊕ Unit ⊕ A) :=
  if b then [Sum.inl false] else []

private theorem countRest (a : List (Unit ⊕ A)) :
    streamEval false countStart countEnd a = a.map Sum.inr := by
  induction a with
  | nil => rfl
  | cons x _ ih => exact congrArg (List.cons (Sum.inr x)) ih

def countedMark (A : Type) (n : ℕ) : Bool ⊕ A := loopMark (.inl false) (.inl true) n

theorem WordTime.mark (n : I → ℕ) (x : I → List A) :
    WordTime (fun t => wordPair (marks (n t)) (x t))
      (fun t => countedMark _ (n t) :: (wordPair (marks (n t)) (x t)).map Sum.inr) := by
  refine (WordTime.stream _ true countStart countEnd).congr (fun _ => rfl) ?_
  intro t
  cases n t with
  | zero =>
    cases x t with
    | nil => rfl
    | cons a as =>
      exact congrArg (fun z => Sum.inl false :: Sum.inr (Sum.inr a) :: z)
        (countRest (as.map Sum.inr))
  | succ j =>
    exact congrArg (fun z => Sum.inl true :: Sum.inr (Sum.inl ()) :: z)
      (countRest (wordPair (marks j) (x t)))

theorem WordTime.unmark (x : I → List A) :
    WordTime (fun t => (x t).map (Sum.inr : A → Bool ⊕ A)) x := by
  refine (WordTime.filterMap _ Sum.getRight?).congr (fun _ => rfl) ?_
  intro t
  induction x t with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

#print axioms counted_length
#print axioms WordTime.mark
#print axioms WordTime.unmark

end Andreev.Bit
