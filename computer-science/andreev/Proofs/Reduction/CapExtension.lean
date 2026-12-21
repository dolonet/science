import NearSetup
import GuardTime

namespace Andreev.Bit

variable {k : ℕ → ℕ}

/-- Round up to a positive power before running the promised cap machine. -/
theorem powers_extension (p : ℕ) [hp : Fact p.Prime]
    (cap : WordTime (fun h : {h : ℕ // 0 < h} => marks (p ^ h.val))
      (fun h => marks (k (p ^ h.val)))) :
    ∃ l : ℕ → ℕ, WordTime marks (fun q => marks (l q)) ∧
      ∀ h : ℕ, 0 < h → k (p ^ h) = l (p ^ h) := by
  let exponent (q : ℕ) : {h : ℕ // 0 < h} :=
    ⟨Nat.clog p (max q 2), Nat.clog_pos hp.out.two_le (le_max_right q 2)⟩
  let l (q : ℕ) := k (p ^ (exponent q).val)
  have input := WordTime.self marks
  have two := WordTime.fixed marks (marks 2)
  have value : WordTime marks (fun q => marks (max q 2)) := by
    refine ((input.le two).cond two input).congr (fun _ => rfl) ?_
    intro q
    by_cases h : q ≤ 2 <;> simp [h, max_def]
  have order := (WordTime.fixed marks (marks p)).powerOrder value
    (fun _ => hp.out.two_le) (fun q => le_max_right q 2)
  refine ⟨l, order.trans (cap.reindex exponent), ?_⟩
  intro h hh
  have ge : 2 ≤ p ^ h := hp.out.two_le.trans
    (by simpa only [pow_one] using pow_le_pow_right' (Nat.one_le_of_lt hp.out.pos) (Nat.one_le_of_lt hh))
  simp only [l, exponent, max_eq_left ge, Nat.clog_pow p h hp.out.two_le]

/-- Redirect nonprime inputs to two before running the promised cap machine. -/
theorem primes_extension
    (cap : WordTime (fun q : {q : ℕ // q.Prime} => marks q.val)
      (fun q => marks (k q.val))) :
    ∃ l : ℕ → ℕ, WordTime marks (fun q => marks (l q)) ∧
      ∀ q : ℕ, q.Prime → k q = l q := by
  let primeInput (q : ℕ) : {q : ℕ // q.Prime} :=
    if h : q.Prime then ⟨q, h⟩ else ⟨2, Nat.prime_two⟩
  let l (q : ℕ) := k (primeInput q).val
  have input := WordTime.self marks
  have redirect : WordTime marks (fun q => marks (primeInput q).val) := by
    refine (input.prime.cond input (WordTime.fixed marks (marks 2))).congr
      (fun _ => rfl) ?_
    intro q
    by_cases h : q.Prime <;> simp [primeInput, h]
  refine ⟨l, redirect.trans (cap.reindex primeInput), ?_⟩
  intro q h
  simp [l, primeInput, h]

#print axioms Andreev.Bit.powers_extension
#print axioms Andreev.Bit.primes_extension

end Andreev.Bit
