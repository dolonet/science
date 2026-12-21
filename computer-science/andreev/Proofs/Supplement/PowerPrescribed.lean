import PowerCutoff
import PowerPlan

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput

private theorem marks_fixed_power {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {m : I → ℕ} (size : WordTime x (fun i => marks (m i)))
    (d : ℕ) : WordTime x (fun i => marks (m i ^ d)) := by
  induction d with
  | zero => simpa only [pow_zero] using WordTime.fixed x (marks 1)
  | succ d ih => simpa only [pow_succ] using ih.mul size

private theorem marks_max_const {I : Type*} {A : Type} [Fintype A]
    {x : I → List A} {m : I → ℕ} (size : WordTime x (fun i => marks (m i)))
    (B : ℕ) : WordTime x (fun i => marks (max B (m i))) := by
  refine (size.add ((WordTime.fixed x (marks B)).sub size)).congr (fun _ => rfl) ?_
  intro i
  congr 1
  omega

/-- A common cutoff works for every admissible fixed exponent. The plan selects
the first power strictly above both the cutoff and the verifier size power. -/
theorem power_prescribed_plan (p : ℕ) [hp : Fact p.Prime] {θ : ℝ} (pos : 0 < θ)
    {k : ℕ → ℕ} (cap : WordTime marks (fun q => marks (k q)))
    (range : ∀ h : ℕ, 0 < h → k (p ^ h) < p ^ h) (N : ℕ)
    (gap : ∀ h : ℕ, N ≤ p ^ h →
      ((p ^ h : ℕ) : ℝ) ^ θ ≤ min ((k (p ^ h) : ℝ) + 1) (((p ^ h : ℕ) : ℝ) - k (p ^ h))) :
    ∃ (B : ℕ) (two : 2 ≤ B), N ≤ B ∧
      ∀ d : ℕ, (4 : ℝ) ≤ d * θ →
        ∃ a : FieldPlan (.powers p) k, a.Solves ∧
          ∀ s : ℕ, a.pick s =
            powerAbove p (max B ((s + 2) ^ d)) (two.trans (le_max_left _ _)) := by
  have admissible : ∃ d : ℕ, (4 : ℝ) ≤ d * θ := by
    obtain ⟨d, bound⟩ := exists_nat_ge ((4 : ℝ) / θ)
    exact ⟨d, (div_le_iff pos).mp bound⟩
  let d₀ := Nat.find admissible
  obtain ⟨C, hpC, enough⟩ := power_cutoff p pos (Nat.find_spec admissible) k
  let B := max C N
  have two : 2 ≤ B := (hp.out.two_le.trans hpC).trans (le_max_left _ _)
  refine ⟨B, two, le_max_right _ _, ?_⟩
  intro d hd
  have exponent : d₀ ≤ d := Nat.find_min' admissible hd
  let target (s : ℕ) := max B ((s + 2) ^ d)
  have lower (s : ℕ) : 2 ≤ target s := two.trans (le_max_left _ _)
  let pick (s : ℕ) := powerAbove p (target s) (lower s)
  have margin (s : ℕ) : 2 ≤ (pick s).d ∧
      (48504000000 : ℝ) * ((s : ℝ) + 2) * Real.logb 2 (pick s).q ≤
        fixedMargin p (pick s).d (k (pick s).q) := by
    have above : target s < (pick s).q := (powerAbove_bounds p (lower s)).1
    have large : C < (pick s).q :=
      ((le_max_left C N).trans (le_max_left _ _)).trans_lt above
    have growth : (s + 2) ^ d₀ < (pick s).q :=
      ((Nat.pow_le_pow_right (by omega) exponent).trans (le_max_right _ _)).trans_lt above
    have hn : N ≤ (pick s).q :=
      ((le_max_right C N).trans (le_max_left _ _)).trans above.le
    exact enough s (pick s).d large growth (gap _ hn)
  let a : FieldPlan (.powers p) k := {
    pick := pick
    below := fun s => range (pick s).d (pick s).positive
    scope := fun _ => rfl
    room := fun s => by
      simpa only [Nat.cast_add, Nat.cast_ofNat] using
        (margin s).2.trans (fixed_room hp.out.two_le)
    write := fun {m} size => WordTime.nearPower p
      (marks_max_const (marks_fixed_power (size.add (WordTime.fixed _ (marks 2))) d) B)
      (fun i => lower (m i)) cap }
  refine ⟨a, ?_, fun _ => rfl⟩
  intro n m c
  have degree (i : List Bool) : 2 ≤ (a.input (c i)).a.f.natDegree := by
    change 2 ≤ (pick (m i)).f.natDegree
    rw [FieldChoice.degree_eq]
    exact (margin (m i)).1
  have room (i : List Bool) : (48504000000 : ℝ) * (a.input (c i)).a.s *
      Real.logb 2 (Q (a.input (c i)).a.f) ≤
        fixedMargin (a.input (c i)).a.p (a.input (c i)).a.f.natDegree (a.input (c i)).cap := by
    change (48504000000 : ℝ) * ((m i + 2 : ℕ) : ℝ) * Real.logb 2 (Q (pick (m i)).f) ≤
      fixedMargin p (pick (m i)).f.natDegree (k (pick (m i)).q)
    rw [FieldChoice.order_eq, FieldChoice.degree_eq]
    simpa only [Nat.cast_add, Nat.cast_ofNat] using (margin (m i)).2
  obtain ⟨w, timed, _⟩ := fixed_single (fun i => a.input (c i)) (fun _ => rfl) degree room
  exact ⟨w, timed⟩

end Andreev.Bit

#print axioms Andreev.Bit.power_prescribed_plan
