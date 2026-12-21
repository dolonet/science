import MatchWord

namespace Andreev.Bit

universe u

/-- Iterate a matching update down to zero, with a unary bound on the number of vertices. -/
theorem MatchTime.countdown {I : Type u} {A : Type} [Fintype A]
    {x : I → List A} {n N : I → ℕ} (m : I → ℕ → ℕ)
    (p : ∀ i r, ForwardMatch (m i r))
    (clock : WordTime x (fun i => marks (n i)))
    (bound : WordTime x (fun i => marks (N i)))
    (limit : ∀ i r, r ≤ n i → m i r ≤ N i)
    (init : MatchTime x (fun i => p i (n i)))
    (step : ∀ (J : Type u) {B : Type} [Fintype B] {y : J → List B}
      (s : J → I) (r : ∀ j, Fin (n (s j))),
      WordTime y (fun j => x (s j)) → WordTime y (fun j => marks (r j).val) →
        MatchTime y (fun j => p (s j) ((r j).val + 1)) →
        MatchTime y (fun j => p (s j) (r j).val)) :
    MatchTime x (fun i => p i 0) := by
  let state := fun i r => wordPair (marks (m i r)) (p i r).word
  have initial : WordTime x (fun i => state i (n i)) :=
    WordTime.pair init.size init.edges
  obtain ⟨q, hq⟩ := (bound.add (bound.mul bound)).size
  have size (i : I) (r : ℕ) (hr : r ≤ n i) :
      (state i r).length ≤ q.eval (x i).length := by
    have hm := limit i r hr
    simp only [state, wordPair_length, marks_length, ForwardMatch.word_length]
    exact (Nat.add_le_add hm (Nat.mul_le_mul hm hm)).trans (by simpa only [marks_length] using hq i)
  have result := WordTime.countdown state q clock initial size (by
    let J := (i : I) × Fin (n i)
    let s : J → I := fun j => j.1
    let r : ∀ j : J, Fin (n (s j)) := fun j => j.2
    let remaining : J → ℕ := fun j => (r j).val + 1
    let env : J → List A := fun j => x (s j)
    let payload : J → List (Unit ⊕ Bool) := fun j => state (s j) (remaining j)
    have readEnv := WordTime.env remaining env payload
    have readIndex : WordTime (fun j => counted (remaining j) (env j) (payload j))
        (fun j => marks (r j).val) := by
      refine ((WordTime.ticks remaining env payload).trans (WordTime.tail _)).congr
        (fun _ => rfl) ?_
      intro j
      change (marks ((r j).val + 1)).tail = marks (r j).val
      rw [marks_succ]
      rfl
    have readState := WordTime.acc remaining env payload
    have next := step J s r readEnv readIndex ⟨readState.left, readState.right⟩
    exact WordTime.pair next.size next.edges)
  exact ⟨result.left, result.right⟩

#print axioms MatchTime.countdown

end Andreev.Bit
