import WordCombine
import MachineBranch

namespace Andreev.Bit

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]
  {x : I → List A} {b : I → Bool} {y z : I → List B}

theorem WordTime.cases (test : WordTime x (fun t => [b t]))
    (yes : WordTime (fun i : {i // b i = true} => x i.val) (fun i => y i.val))
    (no : WordTime (fun i : {i // b i = false} => x i.val) (fun i => y i.val)) :
    WordTime x y :=
  (test.pair (WordTime.self x)).trans (WordTime.branch b yes no)

theorem WordTime.cond (test : WordTime x (fun t => [b t])) (yes : WordTime x y)
    (no : WordTime x z) : WordTime x (fun t => if b t then y t else z t) := by
  refine test.cases ?_ ?_
  · refine (yes.reindex Subtype.val).congr (fun _ => rfl) ?_
    intro i
    simp [i.property]
  · refine (no.reindex Subtype.val).congr (fun _ => rfl) ?_
    intro i
    simp [i.property]

#print axioms WordTime.cases
#print axioms WordTime.cond

end Andreev.Bit
