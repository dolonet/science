import DownLinks
import UpLinks

namespace Andreev.Bit

variable {s d : ℕ} {u : RootProgram s} {x : Fin s → Bool} {S R : Lane d → Bool}

theorem Wiring.solution (h : Wiring u x S R) :
    RootEq (u.read x) u.op u.graph (laneTop S) := by
  intro j
  rw [← h.up.top h.down]
  exact h.top j

theorem Wiring.accepted (h : Wiring u x S R) (big : 2*s < 2^d) :
    AcceptWiring u big x S R ↔ u.accepts big x := by
  rw [AcceptWiring,u.accepts_iff big x _ h.solution]
  exact and_iff_right h

/-- All settings give unique local signals, even for rejecting inputs. -/
theorem wiring_unique (u : RootProgram s) (x : Fin s → Bool) (d : ℕ) :
    ∃! p : (Lane d → Bool) × (Lane d → Bool), Wiring u x p.1 p.2 := by
  obtain ⟨T,eq,uniqueT⟩ := root_unique d (u.read x) u.op u.graph
  obtain ⟨S,⟨hs,top⟩,uniqueS⟩ := down_unique u.graph T
  obtain ⟨R,hr,uniqueR⟩ := up_unique u.graph S hs
  refine ⟨(S,R),⟨hs,hr,?_⟩,?_⟩
  · intro j
    change laneTop S j = rootSource (u.read x) u.op (laneTop R) j
    rw [hr.top hs,top]
    exact eq j
  · rintro ⟨V,W⟩ (h : Wiring u x V W)
    have hv : V = S := uniqueS V ⟨h.down,uniqueT _ h.solution⟩
    subst V
    exact Prod.ext rfl (uniqueR W h.up)

theorem accepting_wiring (u : RootProgram s) (big : 2*s < 2^d) (x : Fin s → Bool) :
    u.accepts big x ↔
      ∃! p : (Lane d → Bool) × (Lane d → Bool), AcceptWiring u big x p.1 p.2 := by
  obtain ⟨p,h,uniq⟩ := wiring_unique u x d
  constructor
  · intro yes
    exact ⟨p,(h.accepted big).mpr yes,fun v hv => uniq v hv.1⟩
  · rintro ⟨v,hv,_⟩
    exact (hv.1.accepted big).mp hv

#print axioms Wiring.solution
#print axioms Wiring.accepted
#print axioms wiring_unique
#print axioms accepting_wiring

end Andreev.Bit
