import WordArrayBuild

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {m n : I → ℕ}

/-- An externally established polynomial bound on the final power
also bounds every intermediate power for a positive base. -/
theorem WordTime.powBounded (p : Polynomial ℕ)
    (base : WordTime x (fun t => marks (m t)))
    (exponent : WordTime x (fun t => marks (n t)))
    (pos : ∀ t, 0 < m t) (limit : ∀ t, m t ^ n t ≤ p.eval (x t).length) :
    WordTime x (fun t => marks (m t ^ n t)) := by
  let v (t : I) (j : ℕ) := marks (m t ^ (n t - j))
  suffices run : WordTime x (fun t => v t 0) by simpa [v] using run
  refine WordTime.countdown v p exponent ?_ ?_ ?_
  · simpa [v] using WordTime.fixed x (marks 1)
  · intro t j _
    simp only [v, marks_length]
    exact (Nat.pow_le_pow_right (pos t) (Nat.sub_le _ _)).trans (limit t)
  · let tick := fun k : (t : I) × Fin (n t) => k.2.val+1
    let en := fun k : (t : I) × Fin (n t) => x k.1
    let value := fun k : (t : I) × Fin (n t) => v k.1 (tick k)
    have factor := (WordTime.env tick en value).trans (base.reindex Sigma.fst)
    refine ((WordTime.acc tick en value).mul factor).congr (fun _ => rfl) ?_
    intro k
    have e : n k.1 - k.2.val = n k.1 - (k.2.val+1) + 1 := by
      have := k.2.isLt
      omega
    dsimp only [v,tick]
    rw [e,pow_succ]

#print axioms WordTime.powBounded

end Andreev.Bit
