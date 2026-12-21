import WordMultiply
import WordCases

namespace Andreev.Bit

open Polynomial

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {m n : I → ℕ}

/-- Subtract one mark per tick, leaving the empty word fixed. -/
theorem WordTime.sub (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => marks (m t - n t)) := by
  obtain ⟨p, hp⟩ := f.size
  let v (t : I) (j : ℕ) := marks (m t - (n t - j))
  change WordTime x (fun t => v t 0)
  refine WordTime.countdown v p g ?_ ?_ ?_
  · simpa [v] using f
  · intro t j _
    simpa only [v, marks_length] using (Nat.sub_le (m t) (n t - j)).trans
      (by simpa only [marks_length] using hp t)
  · let tick := fun k : (t : I) × Fin (n t) => k.2.val + 1
    let en := fun k : (t : I) × Fin (n t) => x k.1
    let value := fun k : (t : I) × Fin (n t) => v k.1 (tick k)
    refine ((WordTime.acc tick en value).trans (WordTime.tail value)).congr
      (fun _ => rfl) ?_
    intro k
    have e : m k.1 - (n k.1 - k.2.val) =
        m k.1 - (n k.1 - (k.2.val + 1)) - 1 := by
      have := k.2.isLt
      omega
    dsimp only [v, value, tick]
    rw [e]
    cases m k.1 - (n k.1 - (k.2.val + 1)) with
    | zero => rfl
    | succ a => rw [marks_succ]; rfl

private theorem marks_isEmpty (a : ℕ) : (marks a).isEmpty = decide (a = 0) := by
  cases a <;> rfl

private theorem wordTime_isZero (f : WordTime x (fun t => marks (m t))) :
    WordTime x (fun t => [decide (m t = 0)]) := by
  simpa only [marks_isEmpty] using
    f.trans (WordTime.testEmpty (fun t => marks (m t)) (fun b => [b]))

theorem WordTime.le (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => [decide (m t ≤ n t)]) := by
  simpa only [Nat.sub_eq_zero_iff_le] using wordTime_isZero (f.sub g)

theorem WordTime.lt (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => [decide (m t < n t)]) :=
  (f.add (WordTime.fixed x (marks 1))).le g

/-- Adding one to the dividend either increments the remainder or carries
one into the quotient. -/
private theorem divMod_succ (a b : ℕ) (hb : 0 < b) :
    (if b ≤ a % b + 1 then (a / b + 1, 0) else (a / b, a % b + 1)) =
      ((a + 1) / b, (a + 1) % b) := by
  have normalize (q r : ℕ) (hr : r < b) (h : b * q + r = a + 1) :
      (q, r) = ((a + 1) / b, (a + 1) % b) := by
    rw [← h, Nat.mul_add_div hb, Nat.mul_add_mod, Nat.div_eq_of_lt hr,
      Nat.mod_eq_of_lt hr, Nat.add_zero]
  have total : b * (a / b) + (a % b + 1) = a + 1 := by
    rw [← Nat.add_assoc, Nat.div_add_mod]
  by_cases carry : b ≤ a % b + 1
  · rw [if_pos carry]
    apply normalize _ _ hb
    have rem_lt := Nat.mod_lt a hb
    have rem_succ : a % b + 1 = b := by omega
    rw [Nat.add_zero, Nat.mul_succ]
    rwa [rem_succ] at total
  · rw [if_neg carry]
    exact normalize _ _ (Nat.lt_of_not_ge carry) total

private theorem wordTime_divMod_pos (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) (hn : ∀ t, 0 < n t) :
    WordTime x (fun t => wordPair (marks (m t / n t)) (marks (m t % n t))) := by
  obtain ⟨p, hp⟩ := f.size
  let q (t : I) (j : ℕ) := (m t - j) / n t
  let r (t : I) (j : ℕ) := (m t - j) % n t
  let v (t : I) (j : ℕ) := wordPair (marks (q t j)) (marks (r t j))
  change WordTime x (fun t => v t 0)
  refine WordTime.countdown v (p + p) f ?_ ?_ ?_
  · simpa [v, q, r] using WordTime.fixed x (wordPair (marks 0) (marks 0))
  · intro t j _
    simp only [v, wordPair_length, marks_length, eval_add]
    have bound : m t - j ≤ p.eval (x t).length := by
      exact (Nat.sub_le _ _).trans (by simpa only [marks_length] using hp t)
    exact Nat.add_le_add ((Nat.div_le_self _ _).trans bound) ((Nat.mod_le _ _).trans bound)
  · let K := (t : I) × Fin (m t)
    let tick := fun k : K => k.2.val + 1
    let en := fun k : K => x k.1
    let value := fun k : K => v k.1 (tick k)
    let input := fun k : K => counted (tick k) (en k) (value k)
    have acc : WordTime input
        (fun k => wordPair (marks (q k.1 (tick k))) (marks (r k.1 (tick k)))) :=
      WordTime.acc tick en value
    have den := (WordTime.env tick en value).trans (g.reindex Sigma.fst)
    have qNext := acc.left.add (WordTime.fixed input (marks 1))
    have rNext := acc.right.add (WordTime.fixed input (marks 1))
    have step := (den.le rNext).cond
      (qNext.pair (WordTime.fixed input (marks 0))) (acc.left.pair rNext)
    refine step.congr (fun _ => rfl) ?_
    intro k
    have next : m k.1 - k.2.val = m k.1 - (k.2.val + 1) + 1 := by
      have := k.2.isLt
      omega
    have update := congrArg (fun z : ℕ × ℕ => wordPair (marks z.1) (marks z.2))
      (divMod_succ (m k.1 - (k.2.val + 1)) (n k.1) (hn k.1))
    dsimp only [v, q, r, tick]
    rw [next]
    by_cases h : n k.1 ≤ (m k.1 - (k.2.val + 1)) % n k.1 + 1 <;>
      simpa [h] using update

/-- Process one dividend mark per iteration, tracking both outputs.
A zero divisor returns the empty quotient and the dividend. -/
private theorem wordTime_divMod (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => wordPair (marks (m t / n t)) (marks (m t % n t))) := by
  refine (wordTime_isZero g).cases ?_ ?_
  · let j := fun i : {t // decide (n t = 0) = true} => i.val
    refine ((WordTime.fixed (x ∘ j) (marks 0)).pair (f.reindex j)).congr
      (fun _ => rfl) ?_
    intro i
    have h : n i.val = 0 := of_decide_eq_true i.property
    simp [h]
  · let j := fun i : {t // decide (n t = 0) = false} => i.val
    refine wordTime_divMod_pos (f.reindex j) (g.reindex j) ?_
    intro i
    exact Nat.pos_of_ne_zero (of_decide_eq_false i.property)

theorem WordTime.mod (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => marks (m t % n t)) :=
  (wordTime_divMod f g).right

theorem WordTime.div (f : WordTime x (fun t => marks (m t)))
    (g : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => marks (m t / n t)) :=
  (wordTime_divMod f g).left

#print axioms WordTime.sub
#print axioms WordTime.le
#print axioms WordTime.lt
#print axioms WordTime.mod
#print axioms WordTime.div

end Andreev.Bit
