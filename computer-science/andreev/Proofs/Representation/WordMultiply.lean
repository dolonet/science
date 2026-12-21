import WordRec

namespace Andreev.Bit

open Polynomial

/-- Multiply two computed unary natural numbers by repeated addition.
There is one machine for all pairs, including zero factors. -/
theorem WordTime.mul {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {m n : I → ℕ} (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => marks (m t * n t)) := by
  obtain ⟨p,hp⟩ := f.size
  obtain ⟨q,hq⟩ := g.size
  simp only [marks_length] at hp hq
  let v (t : I) (j : ℕ) := marks (m t * (n t - j))
  suffices run : WordTime x (fun t => v t 0) by simpa [v] using run
  refine WordTime.countdown v (p*q) g ?_ ?_ ?_
  · simpa [v] using WordTime.fixed x (marks 0)
  · intro t j _
    rw [eval_mul]
    simp only [v, marks_length]
    exact Nat.mul_le_mul (hp t) ((Nat.sub_le _ _).trans (hq t))
  · let tick := fun k : (t : I) × Fin (n t) => k.2.val+1
    let en := fun k : (t : I) × Fin (n t) => x k.1
    let value := fun k : (t : I) × Fin (n t) => v k.1 (tick k)
    have mstep := (WordTime.env tick en value).trans (f.reindex Sigma.fst)
    have sum := (WordTime.acc tick en value).add mstep
    refine sum.congr (fun _ => rfl) ?_
    intro k
    have e : n k.1 - k.2.val = n k.1 - (k.2.val+1) + 1 := by
      have := k.2.isLt
      omega
    dsimp only [v,tick]
    rw [e,Nat.mul_succ]

#print axioms WordTime.mul

end Andreev.Bit
