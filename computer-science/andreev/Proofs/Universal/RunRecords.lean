import RunSignals
import SiteEquiv

namespace Andreev.Bit

variable {s d : ℕ}

noncomputable def runRecords (p : Panel d) (v : Fin s → Bool) : Records d :=
  Classical.choose (unique_records (p.program s) v d).exists

theorem runRecords_spec (p : Panel d) (v : Fin s → Bool) :
    Blanks (runRecords p v) ∧ Wiring (p.program s) v (readSignal (runRecords p v) false)
      (readSignal (runRecords p v) true) :=
  Classical.choose_spec (unique_records (p.program s) v d).exists

theorem pass_iff_run (big : 2*s < 2^d) (p : Panel d) (v : Fin s → Bool) (z : Records d) :
    PassRecords big p (v,z) ↔ z = runRecords p v ∧ (p.program s).accepts big v := by
  rw [show PassRecords big p (v,z) ↔ ValidRecords (p.program s) big v z
    from siteRule_iff big z v p]
  constructor
  · intro h
    exact ⟨(unique_records _ _ _).unique ⟨h.1,h.2.1⟩ (runRecords_spec p v),
      (h.2.1.accepted big).mp h.2⟩
  · rintro ⟨rfl,h⟩
    exact ⟨(runRecords_spec p v).1, ((runRecords_spec p v).2.accepted big).mpr h⟩

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {n h : I → ℕ} {p : ∀ i, Panel (h i)} {v : ∀ i, Fin (n i) → Bool}

/-- The running time includes the signals of unused gates and rejecting inputs. -/
theorem PanelInputTime.records (t : PanelInputTime x n h p v) :
    RecordsTime x h (fun i => runRecords (p i) (v i)) := by
  have signals := t.signals (S := fun i => readSignal (runRecords (p i) (v i)) false)
    (R := fun i => readSignal (runRecords (p i) (v i)) true)
    (fun i => (runRecords_spec (p i) (v i)).2)
  have pack := packSignals_time t.layout.depth t.layout.width signals.1 signals.2
  have eq (i : I) := (runRecords_spec (p i) (v i)).1.recover
  unfold RecordsTime
  simpa only [eq] using pack

#print axioms runRecords_spec
#print axioms pass_iff_run
#print axioms PanelInputTime.records

end Andreev.Bit
