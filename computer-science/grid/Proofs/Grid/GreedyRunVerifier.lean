import Grid.GreedyRunPolynomial

/-! The minimum is the same one as in the decision problem. With the
corresponding rule-count budget, the serialized verifier accepts the
exact bits emitted by greedy selection. -/
namespace Grid.GreedyRun
open Finset Verifier Verifier.Loop Certificate BudgetVerify GreedyCover

theorem exactCover_dictionary {G : Type} [AddCommGroup G] [DecidableEq G]
    (X : Finset G) (full : Bool) (U : RuleTable G) (k : ℕ) :
    Certificate.Dictionary X full U k ↔ ∃ O, ExactCover X full U O ∧ O.card ≤ k := by
  constructor
  · rintro ⟨O,hk,hA,hU⟩
    exact ⟨O,⟨fun _ h => Certificate.allowed_iff.mp (hA _ h),hU⟩,hk⟩
  · rintro ⟨O,⟨hO,hU⟩,hk⟩
    exact ⟨O,hk,fun _ h => Certificate.allowed_iff.mpr (hO h),hU⟩

private theorem target_address (x : Box) (E : Address (screen x.h)) :
    E.val ∈ x.target ↔ meaning x.sides_positive x.rowBit E = true := by
  rw [Box.target,mem_image]
  constructor
  · rintro ⟨F,hF,h⟩
    have he : F = E := Subtype.ext h
    simpa only [he] using (mem_filter.mp hF).2
  · exact fun h => ⟨E,mem_filter.mpr ⟨mem_univ _,h⟩,rfl⟩

theorem checker_printed (x : Box) (full : Bool) (out : List Bool)
    (h : PrintedApprox x full out) :
    ∃ e, readEvidence (volume x.h) (2^volume x.h) out = some e ∧
      (checker x full out = true ↔ e.count ≤ Pipeline.little x.budget) := by
  obtain ⟨e,he,hvalid,hcover,_⟩ := h
  refine ⟨e,he,?_⟩
  rw [checker,he]
  change (x.check full e).1 = true ↔ _
  unfold Box.check verifyIndexed
  rw [metered_eq,indexed_eq x.sides_positive,Layout.run_spec]
  change (e.count ≤ 2^volume x.h ∧ Correct (screen x.h) full x.budget.get
    (decodedRecord x e) (meaning x.sides_positive x.rowBit)) ↔ _
  constructor
  · intro h
    rw [← bit_budget_value]
    exact h.2.1
  · intro hb
    refine ⟨e.bounded,(bit_budget_value x.budget).symm ▸ hb,hvalid,fun E => ?_⟩
    exact (target_address x E).symm.trans (hcover E.val)

theorem printed_against_budget (x : Box) (full : Bool) (out : List Bool)
    (h : PrintedApprox x full out) :
    ∃ e, readEvidence (volume x.h) (2^volume x.h) out = some e ∧
      ∀ k, Certificate.Dictionary (screen x.h) full x.target k →
        (e.count : ℝ) ≤ k*(1+(volume x.h : ℝ)*Real.log 2) := by
  obtain ⟨e,he,_,_,O,_,hm,hb⟩ := h
  refine ⟨e,he,fun k hk => ?_⟩
  obtain ⟨P,hP,hk⟩ := (exactCover_dictionary _ _ _ _).mp hk
  exact hb.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast (hm P hP).trans hk)
    (by positivity))

end Grid.GreedyRun
