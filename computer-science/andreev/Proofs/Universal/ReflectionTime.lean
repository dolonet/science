import TurnTime
import FiniteChart
import TruthTime

namespace Andreev.Bit

open Andreev.Two

variable {I J : Type*} {A B : Type} {x : I → List A} {y : J → List B}
  {F : I → Type} [∀ i, Field (F i)] {f : ∀ i, Numbering (F i)}
  {r : ∀ i, Reflection (F i)}

structure ReflectionTime (x : I → List A) (f : ∀ i, Numbering (F i))
    (r : ∀ i, Reflection (F i)) : Prop where
  a : ValueTime x f (fun i => (r i).a)
  b : ValueTime x f (fun i => (r i).b)
  c : ValueTime x f (fun i => (r i).c)

theorem ReflectionTime.pull [Fintype A] (h : ReflectionTime x f r) (s : J → I)
    (env : WordTime y (fun j => x (s j))) :
    ReflectionTime y (fun j => f (s j)) (fun j => r (s j)) :=
  ⟨h.a.pull s env, h.b.pull s env, h.c.pull s env⟩

noncomputable def projectivePoint {F : Type} [Field F] (u v : F) : Option F := by
  classical
  exact if v = 0 then none else some (u / v)

theorem FieldTime.projective [Fintype A] (h : FieldTime x f) {u v : ∀ i, F i}
    (hu : ValueTime x f u) (hv : ValueTime x f v) :
    ValueTime x (fun i => (f i).option) (fun i => projectivePoint (u i) (v i)) := by
  have hn : ValueTime x (fun i => (f i).option) (fun _ => none) := ValueTime.none
  refine WordTime.congr (ValueTime.cond (hv.eq h.zero) hn (h.div hu hv).some) (fun _ => rfl) ?_
  intro i
  by_cases hv0 : v i = 0
  · simp only [projectivePoint, if_pos hv0, if_pos ((truthBit_iff _).mpr hv0)]
  · simp only [projectivePoint, if_neg hv0, if_neg (mt (truthBit_iff _).mp hv0)]

#print axioms ReflectionTime
#print axioms ReflectionTime.pull
#print axioms FieldTime.projective

end Andreev.Bit
