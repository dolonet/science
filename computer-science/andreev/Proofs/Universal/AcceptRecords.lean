import PackSignals

namespace Andreev.Bit

variable {s d : ℕ}

theorem unique_records (u : RootProgram s) (x : Fin s → Bool) (d : ℕ) :
    ∃! z : Records d, Blanks z ∧ Wiring u x (readSignal z false) (readSignal z true) := by
  obtain ⟨⟨S,R⟩,h,uniq⟩ := wiring_unique u x d
  refine ⟨packSignals S R,⟨packSignals_blanks _ _,?_⟩,?_⟩
  · rw [(packSignals_read S R).1,(packSignals_read S R).2]
    exact h
  · rintro z ⟨hz,hw⟩
    have eq := uniq (readSignal z false,readSignal z true) hw
    exact hz.recover.symm.trans (congrArg (fun p => packSignals p.1 p.2) eq)

/-- Blanks remain constrained for every program, including on rejecting inputs. -/
theorem valid_records (u : RootProgram s) (big : 2*s < 2^d) (x : Fin s → Bool) :
    u.accepts big x ↔ ∃ z, ValidRecords u big x z := by
  obtain ⟨z,⟨empty,h⟩,_⟩ := unique_records u x d
  constructor
  · intro yes
    exact ⟨z,empty,(h.accepted big).mpr yes⟩
  · rintro ⟨w,_,hw⟩
    exact (hw.1.accepted big).mp hw

theorem ValidRecords.unique {u : RootProgram s} {big : 2*s < 2^d} {x : Fin s → Bool}
    {z w : Records d} (hz : ValidRecords u big x z) (hw : ValidRecords u big x w) : z = w :=
  (unique_records u x d).unique ⟨hz.1,hz.2.1⟩ ⟨hw.1,hw.2.1⟩

#print axioms unique_records
#print axioms valid_records
#print axioms ValidRecords.unique

end Andreev.Bit
