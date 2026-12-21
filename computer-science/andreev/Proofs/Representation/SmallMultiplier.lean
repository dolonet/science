import CarryRule

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n b l j : I → ℕ}

private theorem digitTerm
    (digits : WordTime x (fun t => widthBits (n t) (l t)))
    (factor : WordTime x (fun t => marks (b t)))
    (pos : WordTime x (fun t => marks (j t))) (lt : ∀ t, j t < l t) :
    WordTime x (fun t => marks (if digitBit (n t) (j t) then b t else 0)) := by
  have bit := WordTime.ofFn (fun t (i : Fin (l t)) => digitBit (n t) i.val)
    (fun t => ⟨j t,lt t⟩) digits pos
  refine (bit.cond factor (WordTime.fixed x (marks 0))).congr (fun _ => rfl) ?_
  intro t
  cases h : digitBit (n t) (j t) <;> simp [h]

theorem WordTime.carryAt
    (digits : WordTime x (fun t => widthBits (n t) (l t)))
    (factor : WordTime x (fun t => marks (b t)))
    (pos : WordTime x (fun t => marks (j t))) (le : ∀ t, j t ≤ l t) :
    WordTime x (fun t => marks (bitCarry (n t) (b t) (j t))) := by
  let v (t : I) (i : ℕ) := marks (bitCarry (n t) (b t) (j t - i))
  obtain ⟨p,hp⟩ := factor.size
  suffices run : WordTime x (fun t => v t 0) by simpa [v] using run
  refine WordTime.countdown v p pos ?_ ?_ ?_
  · simpa [v,bitCarry] using WordTime.fixed x (marks 0)
  · intro t i _
    simp only [v,marks_length]
    exact (bitCarry_le _ _ _).trans (by simpa only [marks_length] using hp t)
  · let J := (t : I) × Fin (j t)
    let env (a : J) := x a.1
    let time (a : J) := a.2.val + 1
    let acc (a : J) := v a.1 (time a)
    let h := WordTime.env time env acc
    have idx := (h.trans (pos.reindex Sigma.fst)).sub (WordTime.ticks time env acc)
    have small (a : J) : j a.1 - time a < l a.1 := by
      have := a.2.isLt
      have := le a.1
      dsimp only [time]
      omega
    have term := digitTerm (h.trans (digits.reindex Sigma.fst))
      (h.trans (factor.reindex Sigma.fst)) idx small
    have total := (WordTime.acc time env acc).add term
    refine (total.div (WordTime.fixed _ (marks 2))).congr (fun _ => rfl) ?_
    intro a
    have e : j a.1 - a.2.val = j a.1 - time a + 1 := by
      have := a.2.isLt
      dsimp only [time]
      omega
    dsimp only [v]
    rw [e,bitCarry]

/-- Compute the low l bits of the product of a binary word and a unary factor.
No bound on the represented number is used to calculate the low bits. -/
theorem WordTime.smallMul
    (digits : WordTime x (fun t => widthBits (n t) (l t)))
    (factor : WordTime x (fun t => marks (b t))) :
    WordTime x (fun t => widthBits (n t*b t) (l t)) := by
  have count : WordTime x (fun t => marks (l t)) := by
    simpa only [widthBits_length] using digits.trans (WordTime.length _)
  apply WordTime.tabulate (fun t (j : Fin (l t)) => digitBit (n t*b t) j.val) count
  let J := (t : I) × Fin (l t)
  let env (a : J) := x a.1
  let pos (a : J) := marks a.2.val
  have h := WordTime.fst env pos
  have i := WordTime.snd env pos
  have bits := h.trans (digits.reindex Sigma.fst)
  have f := h.trans (factor.reindex Sigma.fst)
  have carry := bits.carryAt f i (fun a => a.2.isLt.le)
  have term := digitTerm bits f i (fun a => a.2.isLt)
  have rem := (carry.add term).mod (WordTime.fixed _ (marks 2))
  refine (rem.equal (WordTime.fixed _ (marks 1))).congr (fun _ => rfl) ?_
  intro a
  rw [digitBit_mul]

#print axioms WordTime.carryAt
#print axioms WordTime.smallMul

end Andreev.Bit
