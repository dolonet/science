import WordBasic
import MachineFrame

namespace Andreev.Bit

variable {I : Type*} {A B D : Type} [Fintype A] [Fintype B] [Fintype D]
    {x : I → List A} {y : I → List B} {z : I → List D}

/-- Apply two independently timed computations to the same input word. -/
theorem WordTime.pair (h : WordTime x y) (g : WordTime x z) :
    WordTime x (fun t => wordPair (y t) (z t)) := by
  have dup : WordTime x (fun t => wordDouble (x t)) :=
    WordTime.bind x (fun a => [Sum.inl a,Sum.inr a])
  have first : WordTime (fun t => wordDouble (x t)) (fun t => wordPair (z t) (x t)) := by
    refine (WordTime.frame _ (y := z) ?_).congr (fun _ => rfl) ?_
    · simpa only [wordDouble_left] using g
    · intro t
      simp only [wordDouble_right,wordPair]
  have flip := (dup.trans first).trans (WordTime.map _ Sum.swap)
  refine flip.trans ((WordTime.frame _ (y := y) ?_).congr (fun _ => rfl) ?_)
  · simpa only [wordSwap_left] using h
  · intro t
    rw [wordSwap_right]; rfl

theorem WordTime.append {w : I → List B} (h : WordTime x y) (g : WordTime x w) :
    WordTime x (fun t => y t ++ w t) :=
  (h.pair g).trans (WordTime.merge y w)

theorem WordTime.left (h : WordTime x (fun t => wordPair (y t) (z t))) : WordTime x y :=
  h.trans (WordTime.fst y z)

theorem WordTime.right (h : WordTime x (fun t => wordPair (y t) (z t))) : WordTime x z :=
  h.trans (WordTime.snd y z)

theorem WordTime.add {m n : I → ℕ} (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) : WordTime x (fun t => marks (m t + n t)) :=
  (f.append g).congr (fun _ => rfl) (fun _ => (marks_add _ _).symm)

#print axioms WordTime.pair
#print axioms WordTime.append
#print axioms WordTime.left
#print axioms WordTime.right
#print axioms WordTime.add

end Andreev.Bit
