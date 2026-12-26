import Grid.GreedyRunPrint

/-! Validity, exact acceptance, and the approximation factor hold for the
records recovered from the emitted bit stream. -/
namespace Grid.GreedyRun
open Finset Verifier Verifier.Loop Certificate BudgetVerify GreedyCover

noncomputable def decodedRecord (x : Box) (e : Evidence (volume x.h) (2^volume x.h)) :=
  (layout x.sides_positive).unpack e.get

def PrintedApprox (x : Box) (full : Bool) (out : List Bool) : Prop :=
  ∃ e, readEvidence (volume x.h) (2^volume x.h) out = some e ∧
    (∀ i, Coherent (decodedRecord x e i) ∧
      Check (screen x.h) full (readCode (decodedRecord x e i))) ∧
    (∀ E, E ∈ x.target ↔ ∃ i, E ∈ decode (screen x.h) (readCode (decodedRecord x e i))) ∧
    (∃ O, ExactCover (screen x.h) full x.target O ∧
      (∀ P, ExactCover (screen x.h) full x.target P → O.card ≤ P.card) ∧
      (e.count : ℝ) ≤ O.card * (1 + (volume x.h : ℝ) * Real.log 2))

set_option maxHeartbeats 800000 in
theorem printPlan_correct (x : Box) (full : Bool) :
    PrintedApprox x full (printPlan x (plan x full)).value := by
  obtain ⟨O,hO,hm,hvalid,hcover,hlen,happrox⟩ := plan_result x full
  let ds := plan x full
  let w (i : Fin ds.length) := recordBit x (ds.get i)
  let e : Evidence (volume x.h) (2^volume x.h) :=
    ⟨ds.length,hlen,printEvidence w,printEvidence_length w⟩
  have hw : decodedRecord x e = fun i => writeCode (screen x.h) (code (ds.get i)) := by
    change (layout x.sides_positive).unpack e.get = _
    have he : e.get = w := printed_get hlen w
    rw [he]
    funext i j
    simp only [Layout.unpack,w,recordBit_eq,Function.comp_apply,Equiv.apply_symm_apply]
  have hcount : (e.count : ℝ) ≤ O.card * (1 + (volume x.h : ℝ) * Real.log 2) := happrox
  have he : readEvidence (volume x.h) (2^volume x.h) (printPlan x ds).value = some e := by
    rw [printPlan_value]
    exact evidence_read x.cells_positive hlen w
  refine ⟨e,he,?_,?_,O,hO,hm,hcount⟩
  · intro i
    rw [hw]
    have h := hvalid (ds.get i) (List.get_mem ds i.val i.isLt)
    exact ⟨write_coherent h,by simpa only [read_write h] using h⟩
  · intro E
    rw [hcover,hw]
    simp only [List.mem_iff_get]
    constructor
    · rintro ⟨d,⟨i,rfl⟩,hE⟩
      have h := hvalid (ds.get i) (List.get_mem ds i.val i.isLt)
      exact ⟨i,by rwa [read_write h]⟩
    · rintro ⟨i,hi⟩
      have h := hvalid (ds.get i) (List.get_mem ds i.val i.isLt)
      exact ⟨ds.get i,⟨i,rfl⟩,by simpa only [read_write h] using hi⟩

end Grid.GreedyRun
