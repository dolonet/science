import Grid.GreedyRunWindow

/-! Linking the output of greedy selection to typed records. -/
namespace Grid.GreedyRun
open Finset Verifier Verifier.Loop Certificate BudgetVerify GreedyCover

def plan (x : Box) (full : Bool) : List (Description (Point x)) :=
  letI := vectorOrder x.sides.length
  serializedPlan (cells x) full (positiveRows x)

def code {G : Type} [DecidableEq G] (d : Description G) : Code G :=
  (d.2.1,d.1 \ d.2.1,d.2.2)

theorem plan_card (x : Box) : (cells x).toFinset.card = volume x.h := by
  rw [List.toFinset_card_of_nodup (cells_nodup x),cells_length]

theorem plan_result (x : Box) (full : Bool) :
    ∃ O, ExactCover (screen x.h) full x.target O ∧
      (∀ P, ExactCover (screen x.h) full x.target P → O.card ≤ P.card) ∧
      (∀ d ∈ plan x full, Check (screen x.h) full (code d)) ∧
      (∀ E, E ∈ x.target ↔ ∃ d ∈ plan x full, E ∈ decode (screen x.h) (code d)) ∧
      (plan x full).length ≤ 2^volume x.h ∧
      ((plan x full).length : ℝ) ≤ O.card * (1 + (volume x.h : ℝ) * Real.log 2) := by
  letI := vectorOrder x.sides.length
  obtain ⟨O,hO,hm,hvalid,hcover,hlen,happrox⟩ :=
    serialized_approximation (b := full) (Grid.axes (Fin x.sides.length))
      (cells_nonempty x) (positiveRows_subset x)
  have he := cells_exact x
  have ht := positiveRows_exact x
  have hr : (positiveRows x).card ≤ 2^volume x.h :=
    (card_le_card (positiveRows_subset x)).trans_eq (by rw [card_powerset,plan_card])
  refine ⟨O,by rwa [← he,← ht],fun P hp => hm P (by rwa [he,ht]),?_,?_,
    hlen.trans hr,by simpa only [plan_card] using happrox⟩
  · intro d hd
    obtain ⟨hv,hf,_,hcount⟩ := hvalid d hd
    obtain ⟨hD,hA,_⟩ := mem_descriptions.mp (mem_descriptionList.mp (serialized_candidates hd))
    have heq : d.2.1 ∪ (d.1 \ d.2.1) = d.1 :=
      union_sdiff_of_subset (mem_powerset.mp hA)
    have hs : d.2.1 ∪ (d.1 \ d.2.1) ⊆ (cells x).toFinset := by
      rw [heq]
      exact (mem_subsets.mp hD).2
    rw [← he]
    exact ⟨hs,fun z hz => fit_displacements hs hv.mask ((fits_iff hv.mask).mpr (hv.fits z hz)),
      hcount,hv,by simpa only [heq] using hf⟩
  · intro E
    simpa only [← he,← ht,decode,code,mem_table] using hcover E

end Grid.GreedyRun
