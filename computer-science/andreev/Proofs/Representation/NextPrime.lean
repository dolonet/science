import FieldVerifier
import TrialTime
import GuardTime
import WordFirst
import FieldOrders

namespace Andreev.Bit

private theorem exists_prime_above (a : ℕ) : ∃ q, a < q ∧ q.Prime := by
  obtain ⟨q, hq, hp⟩ := Nat.exists_infinite_primes (a + 1)
  exact ⟨q, Nat.lt_of_succ_le hq, hp⟩

/-- The least prime strictly above the threshold. -/
def nextPrime (a : ℕ) : ℕ :=
  Nat.find (exists_prime_above a)

theorem nextPrime_spec (a : ℕ) : (nextPrime a).Prime ∧ a < nextPrime a :=
  (Nat.find_spec (exists_prime_above a)).symm

theorem nextPrime_min {a q : ℕ} (h : a < q) (hp : q.Prime) : nextPrime a ≤ q :=
  Nat.find_min' (exists_prime_above a) ⟨h, hp⟩

theorem nextPrime_bounds {a : ℕ} (ha : 2 ≤ a) :
    (nextPrime a).Prime ∧ a < nextPrime a ∧ nextPrime a ≤ 2 * a := by
  obtain ⟨q, hp, hlt, hle⟩ := Nat.exists_prime_lt_and_le_two_mul a (by omega)
  exact ⟨(nextPrime_spec a).1, (nextPrime_spec a).2, (nextPrime_min hlt hp).trans hle⟩

/-- Bounded search with trial division writes the next prime in unary. -/
theorem WordTime.nextPrime {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {a : I → ℕ}
    (threshold : WordTime x (fun t => marks (a t))) (ha : ∀ t, 2 ≤ a t) :
    WordTime x (fun t => marks (Andreev.Bit.nextPrime (a t))) := by
  let n (t : I) := 2 * a t + 1
  let test (t : I) (j : Fin (n t)) := decide (a t < j.val ∧ j.val.Prime)
  let hit (t : I) : Fin (n t) :=
    ⟨Andreev.Bit.nextPrime (a t), Nat.lt_succ_of_le (nextPrime_bounds (ha t)).2.2⟩
  have count : WordTime x (fun t => marks (n t)) := by
    simpa only [n, two_mul] using
      (threshold.add threshold).add (WordTime.fixed x (marks 1))
  refine WordTime.firstFin test count ?_ hit ?_
  · let env (k : (t : I) × Fin (n t)) := x k.1
    let pos (k : (t : I) × Fin (n t)) := marks k.2.val
    have idx := WordTime.snd env pos
    have lower := (WordTime.fst env pos).trans (threshold.reindex Sigma.fst)
    simpa only [test, Bool.decide_and] using (lower.lt idx).two idx.prime Bool.and
  · intro t
    apply firstFin_iff.mpr
    obtain ⟨hp, hlt⟩ := nextPrime_spec (a t)
    refine ⟨decide_eq_true ⟨hlt, hp⟩, fun j hj => decide_eq_false ?_⟩
    rintro ⟨lower, prime⟩
    exact (Nat.not_lt_of_ge (nextPrime_min lower prime)) hj

#print axioms nextPrime
#print axioms nextPrime_spec
#print axioms nextPrime_min
#print axioms nextPrime_bounds
#print axioms WordTime.nextPrime

end Andreev.Bit
