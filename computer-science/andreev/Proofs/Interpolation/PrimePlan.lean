import FieldPlan
import NearTarget

namespace Andreev.Bit

open Andreev.Network Andreev.Unroll DG285.Membership.FieldInput

theorem prime_plan {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ q : ℕ, q.Prime → k q < q) (N C d : ℕ) (hd : 1 ≤ d)
    (large : ∀ s q : ℕ, q.Prime → nearTarget N C d s ≤ q →
      (194016000000 : ℝ) * s * Real.logb 2 q ≤ highMargin q (k q)) :
    ∃ a : FieldPlan .primes k, a.Solves := by
  let target (m : ℕ) := nearTarget N C d (m + 2)
  have target_ge (m : ℕ) : 2 ≤ target m :=
    ((Nat.le_add_right 2 N).trans (Nat.le_add_right (2 + N) (C * (m + 2)))).trans
      (nearTarget_le hd)
  let pick (m : ℕ) := primeAbove (target m)
  have prime (m : ℕ) : (pick m).q.Prime := (primeAbove_bounds (target_ge m)).1
  have margin (m : ℕ) :
      (194016000000 : ℝ) * ((m + 2 : ℕ) : ℝ) * Real.logb 2 (pick m).q ≤
        highMargin (pick m).q (k (pick m).q) :=
    large (m + 2) (pick m).q (prime m) (primeAbove_bounds (target_ge m)).2.1.le
  let plan : FieldPlan .primes k :=
    { pick := pick
      below := fun m => range _ (prime m)
      scope := fun _ => rfl
      room := fun m => (high_budget (prime m).two_le (margin m)).1
      write := fun time =>
        (nearTarget_time N C d (time.add (WordTime.fixed id (marks 2)))).nearPrime
          (fun i => target_ge _) cap }
  refine ⟨plan, ?_⟩
  intro n m c
  have bound (i : List Bool) :
      (194016000000 : ℝ) * (plan.input (c i)).a.s *
        Real.logb 2 (Q (plan.input (c i)).a.f) ≤
          highMargin (Q (plan.input (c i)).a.f) (plan.input (c i)).cap := by
    change (194016000000 : ℝ) * ((m i + 2 : ℕ) : ℝ) *
      Real.logb 2 (Q (pick (m i)).f) ≤ highMargin (Q (pick (m i)).f) (k (pick (m i)).q)
    rw [FieldChoice.order_eq]
    exact margin (m i)
  obtain ⟨w, timed, _⟩ := high_single (fun i => plan.input (c i)) (fun _ => rfl) bound
  exact ⟨w, timed⟩

#print axioms Andreev.Bit.prime_plan

end Andreev.Bit
