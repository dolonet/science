import WordPair

namespace Andreev.Bit

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]

/-- A natural number represented by that many marks. -/
def marks (n : ℕ) := List.replicate n ()

@[simp] theorem marks_length (n : ℕ) : (marks n).length = n := List.length_replicate ..

theorem marks_succ (n : ℕ) : marks (n+1) = () :: marks n := List.replicate_succ ..

theorem marks_add (n m : ℕ) : marks (n+m) = marks n ++ marks m := by
  induction n with
  | zero => simp [marks]
  | succ n ih => rw [Nat.succ_add, marks_succ, ih, marks_succ, List.cons_append]

theorem WordTime.length (x : I → List A) : WordTime x (fun t => marks (x t).length) := by
  refine (WordTime.map x (fun _ => ())).congr (fun _ => rfl) ?_
  intro t
  induction x t with
  | nil => rfl
  | cons _ _ ih => rw [List.map_cons, List.length_cons, marks_succ, ih]

theorem WordTime.tail (x : I → List A) : WordTime x (fun t => (x t).tail) := by
  let δ : Bool → A → Bool × List A := fun b a => (true, if b then [a] else [])
  have aux (w : List A) : streamEval true δ (fun _ => []) w = w := by
    induction w with
    | nil => rfl
    | cons a _ ih => exact congrArg (List.cons a) ih
  refine (WordTime.stream x false δ (fun _ => [])).congr (fun _ => rfl) ?_
  intro t
  cases x t with
  | nil => rfl
  | cons _ as => exact aux as

theorem WordTime.testEmpty (x : I → List A) (f : Bool → List B) :
    WordTime x (fun t => f (x t).isEmpty) := by
  let δ : Bool → A → Bool × List B := fun _ _ => (false,[])
  have aux (w : List A) : streamEval false δ f w = f false := by
    induction w with
    | nil => rfl
    | cons _ _ ih => exact ih
  refine (WordTime.stream x true δ f).congr (fun _ => rfl) ?_
  intro t
  cases x t with
  | nil => rfl
  | cons _ as => exact aux as

theorem WordTime.symbol (x : I → A) (f : A → List B) :
    WordTime (fun t => [x t]) (fun t => f (x t)) := by
  refine (WordTime.bind _ f).congr (fun _ => rfl) ?_
  intro t
  simp

#print axioms marks_add
#print axioms WordTime.length
#print axioms WordTime.tail
#print axioms WordTime.testEmpty
#print axioms WordTime.symbol

end Andreev.Bit
