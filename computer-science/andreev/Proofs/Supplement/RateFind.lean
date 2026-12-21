import RateCheck
import OrderTime

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A]
  {x : I → List A}

local instance (C s q k : ℕ) : Decidable (RateCheck C s q k) := by
  unfold RateCheck
  infer_instance

private theorem WordTime.rateCheck {C : ℕ} {s q k : I → ℕ}
    (size : WordTime x (marks ∘ s)) (order : WordTime x (marks ∘ q))
    (cap : WordTime x (marks ∘ k)) (hq : ∀ i, 2 ≤ q i) :
    WordTime x (fun i => [decide (RateCheck C (s i) (q i) (k i))]) := by
  have logSucc := (order.logTwo hq).add (WordTime.fixed x (marks 1))
  have need := ((WordTime.fixed x (marks C)).mul size).mul (logSucc.mul logSucc)
  have gap := order.sub cap
  have square := ((need.mul need).mul order).le (gap.mul gap)
  have test := (need.le cap).two ((cap.le order).two square Bool.and) Bool.and
  refine test.congr (fun _ => rfl) ?_
  intro i
  simp only [Function.comp_apply, ← Bool.decide_and, RateCheck, hq i, true_and, rateNeed, pow_two]

/-- Search the unary interval from 2 through the supplied upper bound, returning the least hit. -/
theorem WordTime.rateFind {C B : ℕ} {s U : I → ℕ} {k : ℕ → ℕ}
    {G : ℕ → Prop} [DecidablePred G]
    (size : WordTime x (marks ∘ s)) (upper : WordTime x (marks ∘ U))
    (cap : WordTime marks (marks ∘ k)) (guard : WordTime marks (fun q => [decide (G q)]))
    (existsHit : ∀ i, ∃ q ≤ U i, B < q ∧ G q ∧ RateCheck C (s i) q (k q)) :
    ∃ r : I → ℕ, WordTime x (marks ∘ r) ∧
      ∀ i, r i ≤ U i ∧ B < r i ∧ G (r i) ∧ RateCheck C (s i) (r i) (k (r i)) ∧
        ∀ q, B < q → G q → RateCheck C (s i) q (k q) → r i ≤ q := by
  let pass (i : I) (q : ℕ) := B < q ∧ G q ∧ RateCheck C (s i) q (k q)
  letI : ∀ i, DecidablePred (pass i) := fun i q => by
    dsimp [pass]
    infer_instance
  have unbounded (i : I) : ∃ q, pass i q := by
    obtain ⟨q, _, ok⟩ := existsHit i
    exact ⟨q, ok⟩
  let r (i : I) := Nat.find (unbounded i)
  have ok (i : I) : pass i (r i) := Nat.find_spec (unbounded i)
  have least (i : I) {q : ℕ} (h : pass i q) : r i ≤ q :=
    Nat.find_min' (unbounded i) h
  have within (i : I) : r i ≤ U i := by
    obtain ⟨q, bound, h⟩ := existsHit i
    exact (least i h).trans bound
  have two_le (i : I) : 2 ≤ r i := (ok i).2.2.1
  -- Index zero represents order two so every logarithm is in range.
  let n (i : I) := U i - 1
  let test (i : I) (j : Fin (n i)) := decide (pass i (j.val + 2))
  let hit (i : I) : Fin (n i) :=
    ⟨r i - 2, by dsimp [n]; have := within i; have := two_le i; omega⟩
  have count : WordTime x (fun i => marks (n i)) := upper.sub (WordTime.fixed x (marks 1))
  have testTime : WordTime
      (fun z : (i : I) × Fin (n i) => wordPair (x z.1) (marks z.2.val))
      (fun z => [test z.1 z.2]) := by
    let env (z : (i : I) × Fin (n i)) := x z.1
    let pos (z : (i : I) × Fin (n i)) := marks z.2.val
    let input (z : (i : I) × Fin (n i)) := wordPair (env z) (pos z)
    have order := (WordTime.snd env pos).add (WordTime.fixed input (marks 2))
    have capAt := order.trans (cap.reindex (fun z : (i : I) × Fin (n i) => z.2.val + 2))
    have guardAt := order.trans (guard.reindex (fun z : (i : I) × Fin (n i) => z.2.val + 2))
    have sizeAt := (WordTime.fst env pos).trans (size.reindex Sigma.fst)
    have check := sizeAt.rateCheck (C := C) order capAt (fun _ => by omega)
    have above := (WordTime.fixed input (marks B)).lt order
    simpa only [test, pass, Bool.decide_and] using above.two (guardAt.two check Bool.and) Bool.and
  have hitValue (i : I) : (hit i).val + 2 = r i :=
    Nat.sub_add_cancel (two_le i)
  have first (i : I) : (List.finRange (n i)).find? (test i) = some (hit i) := by
    apply firstFin_iff.mpr
    constructor
    · exact decide_eq_true (by rw [hitValue]; exact ok i)
    · intro j hj
      apply decide_eq_false
      intro h
      have hle := least i h
      have he := hitValue i
      omega
  have output := (WordTime.firstFin test count testTime hit first).add
    (WordTime.fixed x (marks 2))
  refine ⟨r, output.congr (fun _ => rfl) (fun i => congrArg marks (hitValue i)), ?_⟩
  intro i
  exact ⟨within i, (ok i).1, (ok i).2.1, (ok i).2.2,
    fun _ hb hg hc => least i ⟨hb, hg, hc⟩⟩

/-- The order search restricted to primes. -/
theorem WordTime.rateFindPrime {C B : ℕ} {s U : I → ℕ} {k : ℕ → ℕ}
    (size : WordTime x (marks ∘ s)) (upper : WordTime x (marks ∘ U))
    (cap : WordTime marks (marks ∘ k))
    (existsHit : ∀ i, ∃ q ≤ U i, B < q ∧ q.Prime ∧ RateCheck C (s i) q (k q)) :
    ∃ r : I → ℕ, WordTime x (marks ∘ r) ∧
      ∀ i, r i ≤ U i ∧ B < r i ∧ (r i).Prime ∧ RateCheck C (s i) (r i) (k (r i)) ∧
        ∀ q, B < q → q.Prime → RateCheck C (s i) q (k q) → r i ≤ q :=
  WordTime.rateFind size upper cap (WordTime.self marks).prime existsHit

private theorem positivePower_iff {p q : ℕ} (hp : 1 < p) :
    (∃ d : ℕ, 0 < d ∧ q = p ^ d) ↔ 0 < Nat.clog p q ∧ q = p ^ Nat.clog p q := by
  constructor
  · rintro ⟨d, hd, rfl⟩
    rw [Nat.clog_pow _ _ hp]
    exact ⟨hd, rfl⟩
  · rintro ⟨hd, he⟩
    exact ⟨_, hd, he⟩

private def positivePowerDecidable {p : ℕ} (hp : 1 < p) (q : ℕ) :
    Decidable (∃ d : ℕ, 0 < d ∧ q = p ^ d) :=
  decidable_of_iff _ (positivePower_iff hp).symm

private theorem positivePowerTime {p : ℕ} (hp : 1 < p) :
    letI := positivePowerDecidable hp
    WordTime marks (fun q => [decide (∃ d : ℕ, 0 < d ∧ q = p ^ d)]) := by
  letI := positivePowerDecidable hp
  have lower := (WordTime.fixed marks (marks 2)).le (WordTime.self marks)
  refine lower.cases ?_ ?_
  · let Q := {q : ℕ // decide (2 ≤ q) = true}
    let input (q : Q) := marks q.val
    have hq (q : Q) : 2 ≤ q.val := of_decide_eq_true q.property
    have rounded := (WordTime.fixed input (marks p)).powerOrder (WordTime.self input)
      (fun _ => hp) hq
    refine ((WordTime.self input).listEq rounded).congr (fun _ => rfl) ?_
    intro q
    apply congrArg (fun b : Bool => [b])
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, positivePower_iff hp,
      Nat.clog_pos hp (hq q), true_and, input]
    constructor
    · intro he
      simpa only [marks_length] using congrArg List.length he
    · exact congrArg marks
  · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
    intro q
    have hq := of_decide_eq_false q.property
    have hno : ¬∃ d : ℕ, 0 < d ∧ q.val = p ^ d := by
      rintro ⟨d, hd, he⟩
      exact hq (calc
        2 ≤ p ^ 1 := by simpa using hp
        _ ≤ p ^ d := pow_le_pow_right' (Nat.le_of_lt hp) hd
        _ = q.val := he.symm)
    simp [hno]

/-- The order search restricted to positive powers of a fixed prime. -/
theorem WordTime.rateFindPower {C B p : ℕ} {s U : I → ℕ} {k : ℕ → ℕ}
    (hp : p.Prime) (size : WordTime x (marks ∘ s)) (upper : WordTime x (marks ∘ U))
    (cap : WordTime marks (marks ∘ k))
    (existsHit : ∀ i, ∃ q ≤ U i, B < q ∧ (∃ d : ℕ, 0 < d ∧ q = p ^ d) ∧
      RateCheck C (s i) q (k q)) :
    ∃ r : I → ℕ, WordTime x (marks ∘ r) ∧
      ∀ i, r i ≤ U i ∧ B < r i ∧ (∃ d : ℕ, 0 < d ∧ r i = p ^ d) ∧
        RateCheck C (s i) (r i) (k (r i)) ∧
        ∀ q, B < q → (∃ d : ℕ, 0 < d ∧ q = p ^ d) → RateCheck C (s i) q (k q) → r i ≤ q := by
  letI := positivePowerDecidable hp.two_le
  exact WordTime.rateFind size upper cap (positivePowerTime hp.two_le) existsHit

#print axioms Andreev.Bit.WordTime.rateFind
#print axioms Andreev.Bit.WordTime.rateFindPrime
#print axioms Andreev.Bit.WordTime.rateFindPower

end Andreev.Bit
