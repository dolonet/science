import Conflicts

namespace Andreev.Bit

open Matrix

variable {E : Type} (R : Bool → E → E → Prop)

noncomputable def pairTarget (a : Bool × E × E) : ZMod 2 := by
  classical
  exact if R a.1 a.2.1 a.2.2 then 1 else 0

/-- Only conflicting pairs give a nonzero row. Their two colors sum to one. -/
noncomputable def pairSystem : Matrix (Bool × E × E) E (ZMod 2) := by
  classical
  exact fun a e => if R a.1 a.2.1 a.2.2 then
    (if e = a.2.1 then 1 else 0) + (if e = a.2.2 then 1 else 0) else 0

theorem pairSystem_iff [Fintype E] (x : E → ZMod 2) :
    pairSystem R *ᵥ x = pairTarget R ↔ ∀ b e f, R b e f → x e + x f = 1 := by
  classical
  have row (b : Bool) (e f : E) :
      (pairSystem R *ᵥ x) (b,e,f) = pairTarget R (b,e,f) ↔
      (R b e f → x e + x f = 1) := by
    by_cases h : R b e f
    · simp [mulVec, dotProduct, pairSystem, pairTarget, h, add_mul,
        Finset.sum_add_distrib, ite_mul]
    · simp [mulVec, dotProduct, pairSystem, pairTarget, h]
  constructor
  · exact fun h b e f => (row b e f).mp (congrFun h _)
  · rintro h
    funext ⟨b,e,f⟩
    exact (row b e f).mpr (h b e f)

noncomputable def pairOrder (n : Numbering E) :=
  Numbering.bool.prod (n.prod n)

noncomputable def pairVector [Fintype E] (n : Numbering E) :=
  pivotMatrix (pairOrder n) n (pairSystem R) *ᵥ pairTarget R

noncomputable def pairColor [Fintype E] (n : Numbering E) (e : E) : Bool :=
  truthBit (pairVector R n e = 1)

#print axioms pairSystem_iff
#print axioms pairVector
#print axioms pairColor

end Andreev.Bit
