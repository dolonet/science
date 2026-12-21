import FieldPlan

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

/-- Choose a power of the fixed prime using the verifier size and the degree gap. -/
theorem power_plan (p : ℕ) [hp : Fact p.Prime] {θ : ℝ} (pos : 0 < θ)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ h : ℕ, 0 < h → k (p^h) < p^h) (B : ℕ)
    (gap : ∀ h : ℕ, B ≤ p^h →
      ((p^h : ℕ) : ℝ)^θ ≤ min ((k (p^h) : ℝ)+1) (((p^h : ℕ) : ℝ)-k (p^h))) :
    ∃ a : FieldPlan (.powers p) k, a.Solves := by
  obtain ⟨N, C, d, hd, enough⟩ := near_fixed hp.out pos k B gap
  let bound (m : ℕ) := nearTarget N C d (m+2)
  have two (m : ℕ) : 2 ≤ bound m :=
    (Nat.le_add_right 2 N).trans ((Nat.le_add_right _ _).trans (nearTarget_le hd))
  let pick (m : ℕ) := powerAbove p (bound m) (two m)
  have margin (m : ℕ) : 2 ≤ (pick m).d ∧
      (48504000000 : ℝ) * ((m+2 : ℕ) : ℝ) * Real.logb 2 (pick m).q ≤
        fixedMargin p (pick m).d (k (pick m).q) :=
    enough (m+2) (pick m).d (powerAbove_bounds p (two m)).1.le
  let a : FieldPlan (.powers p) k := {
    pick := pick
    below := fun m => range (pick m).d (pick m).positive
    scope := fun _ => rfl
    room := fun m => (margin m).2.trans (fixed_room hp.out.two_le)
    write := fun {m} size => WordTime.nearPower p
      (nearTarget_time N C d (size.add (WordTime.fixed _ (marks 2))))
      (fun i => two (m i)) cap }
  refine ⟨a, ?_⟩
  intro n m c
  have degree (i : List Bool) : 2 ≤ (a.input (c i)).a.f.natDegree := by
    change 2 ≤ (pick (m i)).f.natDegree
    rw [FieldChoice.degree_eq]
    exact (margin (m i)).1
  have room (i : List Bool) : (48504000000 : ℝ) * (a.input (c i)).a.s *
      Real.logb 2 (Q (a.input (c i)).a.f) ≤
        fixedMargin (a.input (c i)).a.p (a.input (c i)).a.f.natDegree (a.input (c i)).cap := by
    change (48504000000 : ℝ) * ((m i+2 : ℕ) : ℝ) * Real.logb 2 (Q (pick (m i)).f) ≤
      fixedMargin p (pick (m i)).f.natDegree (k (pick (m i)).q)
    rw [FieldChoice.order_eq, FieldChoice.degree_eq]
    exact (margin (m i)).2
  obtain ⟨w, timed, _⟩ := fixed_single (fun i => a.input (c i)) (fun _ => rfl) degree room
  exact ⟨w, timed⟩

end Andreev.Bit

#print axioms Andreev.Bit.power_plan
