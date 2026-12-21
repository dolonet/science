import WordCount

namespace Andreev.Bit

open Polynomial

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]

/-- A counted loop. The step must return a fresh copy of the environment
and the decremented count, on the same tape as the next payload. -/
theorem WordTime.counted_loop (x : I → List A) (n : I → ℕ) (v : I → ℕ → List B)
    (q : Polynomial ℕ) (size : ∀ t j, j ≤ n t → (v t j).length ≤ q.eval (x t).length)
    (step : WordTime
      (fun k : (t : I) × Fin (n t) => counted (k.2.val+1) (x k.1) (v k.1 (k.2.val+1)))
      (fun k => counted k.2.val (x k.1) (v k.1 k.2.val))) :
    WordTime (fun t => counted (n t) (x t) (v t (n t))) (fun t => v t 0) := by
  let state (t : I) (j : ℕ) := counted j (x t) (v t j)
  let payload (t : I) (j : ℕ) := (state t j).map
    (Sum.inr : Unit ⊕ A ⊕ B → Bool ⊕ Unit ⊕ A ⊕ B)
  have length (t : I) (j : ℕ) :
      (payload t j).length = j + ((x t).length + (v t j).length) := by
    simp [payload,state]
  let stop : Bool ⊕ Unit ⊕ A ⊕ B := .inl false
  let go : Bool ⊕ Unit ⊕ A ⊕ B := .inl true
  have act : WordTime
      (fun k : (t : I) × Fin (n t) => payload k.1 (k.2.val+1))
      (fun k => loopMark stop go k.2.val :: payload k.1 k.2.val) := by
    exact ((WordTime.unmark _).trans step).trans
      (WordTime.mark (fun k : (t : I) × Fin (n t) => k.2.val)
        (fun k => wordPair (x k.1) (v k.1 k.2.val)))
  have init : WordTime (fun t => state t (n t))
      (fun t => loopMark stop go (n t) :: payload t (n t)) :=
    WordTime.mark n (fun t => wordPair (x t) (v t (n t)))
  have run := WordTime.iterate stop go (by simp [stop,go]) n payload (X+q)
    (by intro t; rw [eval_add,eval_X,length]; omega)
    (by
      intro t j hj
      rw [eval_add,eval_X,length,length]
      have hv := (size t j hj).trans (poly_eval_mono q
        (show (x t).length ≤ n t + ((x t).length + (v t (n t)).length) + 1 by omega))
      omega)
    act
  have finish : WordTime (fun t => payload t 0) (fun t => v t 0) :=
    ((WordTime.unmark (fun t => state t 0)).trans
      (WordTime.snd (fun _ => marks 0) (fun t => wordPair (x t) (v t 0)))).trans
      (WordTime.snd x (fun t => v t 0))
  exact init.trans (run.trans finish)

#print axioms WordTime.counted_loop

end Andreev.Bit
