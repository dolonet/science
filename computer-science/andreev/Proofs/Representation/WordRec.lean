import WordCombine
import WordIterate

namespace Andreev.Bit

open Polynomial

variable {I : Type*} {A B : Type} [Fintype A] [Fintype B]
  {x : I → List A} {n : I → ℕ} {y : I → List B}

theorem WordTime.ticks (n : I → ℕ) (x : I → List A) (y : I → List B) :
    WordTime (fun t => counted (n t) (x t) (y t)) (fun t => marks (n t)) :=
  WordTime.fst _ _

theorem WordTime.env (n : I → ℕ) (x : I → List A) (y : I → List B) :
    WordTime (fun t => counted (n t) (x t) (y t)) x :=
  (WordTime.snd _ (fun t => wordPair (x t) (y t))).trans (WordTime.fst x y)

theorem WordTime.acc (n : I → ℕ) (x : I → List A) (y : I → List B) :
    WordTime (fun t => counted (n t) (x t) (y t)) y :=
  (WordTime.snd _ (fun t => wordPair (x t) (y t))).trans (WordTime.snd x y)

/-- Start, clock and state update are all paid for. The clock counts
down from n. At each step the body sees its current positive value. -/
theorem WordTime.countdown (v : I → ℕ → List B) (q : Polynomial ℕ)
    (clock : WordTime x (fun t => marks (n t)))
    (init : WordTime x (fun t => v t (n t)))
    (size : ∀ t j, j ≤ n t → (v t j).length ≤ q.eval (x t).length)
    (step : WordTime
      (fun k : (t : I) × Fin (n t) => counted (k.2.val+1) (x k.1) (v k.1 (k.2.val+1)))
      (fun k => v k.1 k.2.val)) :
    WordTime x (fun t => v t 0) := by
  refine (clock.pair ((WordTime.self x).pair init)).trans
    (WordTime.counted_loop x n v q size ?_)
  let remaining := fun k : (t : I) × Fin (n t) => k.2.val+1
  let env := fun k : (t : I) × Fin (n t) => x k.1
  let payload := fun k : (t : I) × Fin (n t) => v k.1 (k.2.val+1)
  have tail := (WordTime.ticks remaining env payload).trans (WordTime.tail _)
  have sub : WordTime (fun k => counted (remaining k) (env k) (payload k))
      (fun k => marks k.2.val) := by
    refine tail.congr (fun _ => rfl) ?_
    intro k
    rw [show remaining k = k.2.val+1 by rfl,marks_succ]
    rfl
  exact sub.pair ((WordTime.env remaining env payload).pair step)

#print axioms WordTime.ticks
#print axioms WordTime.env
#print axioms WordTime.acc
#print axioms WordTime.countdown

end Andreev.Bit
