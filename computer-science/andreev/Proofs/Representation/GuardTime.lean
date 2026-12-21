import PresentedReadout
import WordPower

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A} {p d n : I → ℕ}

/-- Check primality by testing the proper divisors in the unary input range. -/
theorem WordTime.prime (base : WordTime x (fun t => marks (p t))) :
    WordTime x (fun t => [decide (p t).Prime]) := by
  let trial (t : I) (j : Fin (p t)) := decide (j.val < 2 ∨ p t % j.val ≠ 0)
  let env := fun k : (t : I) × Fin (p t) => x k.1
  let pos := fun k : (t : I) × Fin (p t) => marks k.2.val
  let input := fun k => wordPair (env k) (pos k)
  have idx := WordTime.snd env pos
  have dividend := (WordTime.fst env pos).trans (base.reindex Sigma.fst)
  have rem := dividend.mod idx
  have passes := (idx.lt (WordTime.fixed input (marks 2))).cond
    (WordTime.fixed input [true]) ((WordTime.fixed input (marks 0)).lt rem)
  have tests := WordTime.allFin trial base (passes.congr (fun _ => rfl) (by
    intro k
    dsimp only [trial]
    by_cases h : k.2.val < 2 <;> simp [h, Nat.pos_iff_ne_zero]))
  have check := ((WordTime.fixed x (marks 2)).le base).cond tests
    (WordTime.fixed x [false])
  refine check.congr (fun _ => rfl) ?_
  intro t
  by_cases h : 2 ≤ p t
  · rw [if_pos (decide_eq_true h)]
    apply congrArg (fun b : Bool => [b])
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq, Nat.prime_def_lt', List.all_eq_true, and_iff_right h]
    constructor
    · intro pass j hj hlt dvd
      have ok := pass ⟨j, hlt⟩ (List.mem_finRange _)
      exact (of_decide_eq_true ok).elim (Nat.not_lt_of_ge hj)
        (fun hmod => hmod ((Nat.dvd_iff_mod_eq_zero j (p t)).mp dvd))
    · intro primeLike j _
      apply decide_eq_true
      by_cases hj : j.val < 2
      · exact Or.inl hj
      · exact Or.inr (fun hmod =>
          primeLike j.val (Nat.le_of_not_gt hj) j.isLt
            ((Nat.dvd_iff_mod_eq_zero j.val (p t)).mpr hmod))
  · have hn : ¬(p t).Prime := fun hp => h hp.two_le
    simp [h, hn]

private theorem wordTimeMin {a b : I → ℕ}
    (f : WordTime x (fun t => marks (a t)))
    (g : WordTime x (fun t => marks (b t))) :
    WordTime x (fun t => marks (min (a t) (b t))) := by
  refine ((f.le g).cond f g).congr (fun _ => rfl) ?_
  intro t
  by_cases h : a t ≤ b t <;> simp [min_def, h]

private theorem min_mul_step (cap z b : ℕ) :
    min cap (min cap z * b) = min cap (z * b) := by
  by_cases hz : z ≤ cap
  · rw [min_eq_right hz]
  · have hc : cap ≤ z := Nat.le_of_lt (Nat.lt_of_not_ge hz)
    rw [min_eq_left hc]
    by_cases hb : b = 0
    · simp [hb]
    · have hcap : cap ≤ cap * b := Nat.le_mul_of_pos_right cap (Nat.pos_of_ne_zero hb)
      rw [min_eq_left hcap, min_eq_left (hcap.trans (Nat.mul_le_mul_right b hc))]

/-- Compute a unary power with a cap, bounding the accumulator at every step. -/
theorem WordTime.cappedPow (base : WordTime x (fun t => marks (p t)))
    (exponent : WordTime x (fun t => marks (d t)))
    (cutoff : WordTime x (fun t => marks (n t))) :
    WordTime x (fun t => marks (min (n t + 1) (p t ^ d t))) := by
  have cap := cutoff.add (WordTime.fixed x (marks 1))
  obtain ⟨q, hq⟩ := cap.size
  let v (t : I) (j : ℕ) := marks (min (n t + 1) (p t ^ (d t - j)))
  suffices run : WordTime x (fun t => v t 0) by simpa [v] using run
  refine WordTime.countdown v q exponent ?_ ?_ ?_
  · apply (WordTime.fixed x (marks 1)).congr (fun _ => rfl)
    intro t
    simp [v, min_eq_right (show 1 ≤ n t + 1 by omega)]
  · intro t j _
    simp only [v, marks_length]
    exact (min_le_left _ _).trans (by simpa only [marks_length] using hq t)
  · let tick := fun k : (t : I) × Fin (d t) => k.2.val + 1
    let en := fun k : (t : I) × Fin (d t) => x k.1
    let value := fun k : (t : I) × Fin (d t) => v k.1 (tick k)
    have factor := (WordTime.env tick en value).trans (base.reindex Sigma.fst)
    have limit := (WordTime.env tick en value).trans (cap.reindex Sigma.fst)
    refine (wordTimeMin limit ((WordTime.acc tick en value).mul factor)).congr
      (fun _ => rfl) ?_
    intro k
    have e : d k.1 - k.2.val = d k.1 - (k.2.val + 1) + 1 := by
      have := k.2.isLt
      omega
    dsimp only [v, tick]
    rw [e, pow_succ, min_mul_step]

#print axioms WordTime.prime
#print axioms WordTime.cappedPow

end Andreev.Bit
