import WordStream

namespace Andreev.Bit

variable {I : Type*} {A B D : Type}

/-- Encoding two words using separate copies of their alphabets. Either
word may be empty, including the case where both are empty. -/
def wordPair (x : List A) (y : List B) : List (A ⊕ B) :=
  x.map Sum.inl ++ y.map Sum.inr

@[simp] theorem wordPair_length (x : List A) (y : List B) :
    (wordPair x y).length = x.length + y.length := by simp [wordPair]

@[simp] theorem wordPair_left (x : List A) (y : List B) :
    (wordPair x y).filterMap Sum.getLeft? = x := by
  induction x with
  | nil =>
    induction y with
    | nil => rfl
    | cons _ _ ih => exact ih
  | cons a xs ih => exact congrArg (List.cons a) ih

@[simp] theorem wordPair_right (x : List A) (y : List B) :
    (wordPair x y).filterMap Sum.getRight? = y := by
  induction x with
  | nil =>
    induction y with
    | nil => rfl
    | cons b ys ih => exact congrArg (List.cons b) ih
  | cons _ _ ih => exact ih

theorem wordPair_injective (x x' : List A) (y y' : List B)
    (h : wordPair x y = wordPair x' y') : x = x' ∧ y = y' := by
  constructor
  · simpa only [wordPair_left] using congrArg (List.filterMap Sum.getLeft?) h
  · simpa only [wordPair_right] using congrArg (List.filterMap Sum.getRight?) h

variable [Fintype A] [Fintype B] [Fintype D]

theorem WordTime.self (x : I → List A) : WordTime x x := by
  simpa only [List.map_id] using WordTime.map x id

theorem WordTime.fst (x : I → List A) (y : I → List B) :
    WordTime (fun t => wordPair (x t) (y t)) x := by
  simpa only [wordPair_left] using
    WordTime.filterMap (fun t => wordPair (x t) (y t)) Sum.getLeft?

theorem WordTime.snd (x : I → List A) (y : I → List B) :
    WordTime (fun t => wordPair (x t) (y t)) y := by
  simpa only [wordPair_right] using
    WordTime.filterMap (fun t => wordPair (x t) (y t)) Sum.getRight?

theorem WordTime.merge (x y : I → List A) :
    WordTime (fun t => wordPair (x t) (y t)) (fun t => x t ++ y t) := by
  refine (WordTime.map _ (Sum.elim id id : A ⊕ A → A)).congr (fun _ => rfl) ?_
  intro t
  simp [wordPair, List.map_map, Function.comp_def]

/-- Interleave two tagged copies of a word in one pass. -/
def wordDouble (xs : List A) : List (A ⊕ A) := xs.bind fun a => [.inl a,.inr a]

@[simp] theorem wordDouble_left (xs : List A) :
    (wordDouble xs).filterMap Sum.getLeft? = xs := by
  induction xs with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

@[simp] theorem wordDouble_right (xs : List A) :
    (wordDouble xs).filterMap Sum.getRight? = xs := by
  induction xs with
  | nil => rfl
  | cons a _ ih => exact congrArg (List.cons a) ih

@[simp] theorem wordSwap_left (x : List A) (y : List B) :
    ((wordPair x y).map Sum.swap).filterMap Sum.getLeft? = y := by
  induction x with
  | nil =>
    induction y with
    | nil => rfl
    | cons b _ ih => exact congrArg (List.cons b) ih
  | cons _ _ ih => exact ih

@[simp] theorem wordSwap_right (x : List A) (y : List B) :
    ((wordPair x y).map Sum.swap).filterMap Sum.getRight? = x := by
  induction x with
  | nil =>
    induction y with
    | nil => rfl
    | cons _ _ ih => exact ih
  | cons a _ ih => exact congrArg (List.cons a) ih

#print axioms wordPair
#print axioms wordPair_injective
#print axioms WordTime.self
#print axioms WordTime.fst
#print axioms WordTime.snd
#print axioms WordTime.merge
#print axioms wordDouble_left
#print axioms wordDouble_right

end Andreev.Bit
