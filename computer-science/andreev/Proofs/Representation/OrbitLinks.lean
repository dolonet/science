import OrbitSets
import Regions
import Trails

namespace Andreev.Routing

open Andreev.Word (Joined step turn)
open Finset

/-- The endpoint of an address on the side with parameter one. -/
noncomputable def LEnd {K : Type} [Field K] [DecidableEq K] (x : Option K) :
    Finset (Option K) ⊕ Finset (Option K) :=
  .inl (orb 1 x)

/-- The endpoint of an address on the side with parameter c. -/
noncomputable def REnd {K : Type} [Field K] [DecidableEq K] (c : K) (x : Option K) :
    Finset (Option K) ⊕ Finset (Option K) :=
  .inr (orb c x)

variable {K : Type} [Field K] [DecidableEq K] {c : K} {F G : Finset (Option K)}

/-- A joined set of addresses connects all vertices incident to its edges. -/
theorem orbit_linked (hc : c ≠ 0) (h : Joined c F) : Linked LEnd (REnd c) F := by
  intro P hedge u v hu hv hp
  obtain ⟨x, hx, hxu⟩ := hu
  obtain ⟨y, hy, hyv⟩ := hv
  have hend (z : Option K) (hz : z ∈ F) (w)
      (hzw : LEnd z = w ∨ REnd c z = w) : P (LEnd z) ↔ P w := by
    rcases hzw with rfl | rfl
    · exact Iff.rfl
    · exact hedge z hz
  have hstep (z : Option K) (hz : z ∈ F) (b : Bool) (hb : step c b z ∈ F) :
      P (LEnd z) ↔ P (LEnd (step c b z)) := by
    cases b
    · change P (LEnd z) ↔ P (LEnd (turn 1 z))
      simp only [LEnd, orb_turn one_ne_zero]
    · change turn c z ∈ F at hb
      change P (LEnd z) ↔ P (LEnd (turn c z))
      have hr : REnd c z = REnd c (turn c z) := by
        simp only [REnd, orb_turn hc]
      exact (hedge z hz).trans (hr ▸ (hedge (turn c z) hb).symm)
  exact (hend y hy v hyv).mp
    ((h (fun z => P (LEnd z)) hstep x hx y hy).mp ((hend x hx u hxu).mpr hp))

/-- Avoiding every address in the orbit neighborhoods prevents a shared endpoint. -/
theorem orbit_separate (hc : c ≠ 0) (h : Disjoint G (F.biUnion (touch c))) :
    ¬ Meets LEnd (REnd c) F G := by
  rintro ⟨v, ⟨x, hx, hxv⟩, ⟨y, hy, hyv⟩⟩
  apply (Finset.disjoint_left.mp h) hy
  apply mem_biUnion.mpr
  refine ⟨x, hx, ?_⟩
  rcases hxv with hxv | hxv <;> rcases hyv with hyv | hyv
  · have heq : orb 1 y = orb 1 x := Sum.inl.inj (hyv.trans hxv.symm)
    exact mem_union_left _ ((orb_eq one_ne_zero _ _).mp heq)
  · exact Sum.noConfusion (hxv.trans hyv.symm)
  · exact Sum.noConfusion (hxv.trans hyv.symm)
  · have heq : orb c y = orb c x := Sum.inr.inj (hyv.trans hxv.symm)
    exact mem_union_right _ ((orb_eq hc _ _).mp heq)

#print axioms orbit_linked
#print axioms orbit_separate

end Andreev.Routing
