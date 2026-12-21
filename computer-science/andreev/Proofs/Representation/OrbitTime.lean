import RoutePredicate
import SafeRoutes

namespace Andreev.Bit

open Andreev.CubicFiber (tau)
open Andreev.Routing (Good orb touch)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {K : I → Type} [∀ i, Field (K i)] {e : ∀ i, Numbering (K i)}
  {c : ∀ i, K i} {u v : ∀ i, Option (K i)}

private theorem tauTime (field : FieldTime x e) {z : ∀ i, K i}
    (hc : ValueTime x e c) (hz : ValueTime x e z) :
    ValueTime x e (fun i => tau (c i) (z i)) :=
  field.div (field.pow hc (WordTime.fixed x (marks 2))) (field.sub hc hz)

/-- Test the finite-point and fixed-point exclusions used in route sampling. -/
theorem FieldTime.good (field : FieldTime x e) (hc : ValueTime x e c)
    (hu : ValueTime x (fun i => (e i).option) u) :
    WordTime x (fun i => [truthBit (Good (c i) (u i))]) := by
  refine hu.optionCases ?_ ?_
  · refine (WordTime.fixed _ [false]).congr (fun _ => rfl) ?_
    intro j
    congr 1
    apply Bool.eq_iff_iff.mpr
    simp [Good, j.property]
  · intro hz
    let J := (i : I) × {z : K i // u i = some z}
    let s (j : J) := j.1
    have fld : FieldTime (fun j => x (s j)) (fun j => e (s j)) :=
      ⟨field.size.reindex s, field.plus.reindex s, field.times.reindex s⟩
    have arg := hc.reindex s
    have nonzero := (hz.eq fld.zero).truthNot
    have notOne := (hz.eq fld.one).truthNot
    have notArg := (hz.eq arg).truthNot
    have notFixedOne := ((tauTime fld fld.one hz).eq hz).truthNot
    have notFixedArg := ((tauTime fld arg hz).eq hz).truthNot
    refine (nonzero.truthAnd (notOne.truthAnd (notArg.truthAnd
      (notFixedOne.truthAnd notFixedArg)))).congr (fun _ => rfl) ?_
    intro j
    simp [Good, s, j.2.property]

variable [∀ i, DecidableEq (K i)]

/-- Test membership in the orbit by comparing its three displayed points. -/
theorem FieldTime.inOrb (field : FieldTime x e) (hc : ValueTime x e c)
    (hu : ValueTime x (fun i => (e i).option) u)
    (hv : ValueTime x (fun i => (e i).option) v) :
    WordTime x (fun i => [truthBit (v i ∈ orb (c i) (u i))]) := by
  have first := field.turn hc hu
  have second := field.turn hc first
  refine ((hv.eq hu).truthOr ((hv.eq first).truthOr (hv.eq second))).congr
    (fun _ => rfl) ?_
  intro i
  simp only [orb, Finset.mem_insert, Finset.mem_singleton]

/-- Test membership in the union of the two orbits used in route sampling. -/
theorem FieldTime.inTouch (field : FieldTime x e) (hc : ValueTime x e c)
    (hu : ValueTime x (fun i => (e i).option) u)
    (hv : ValueTime x (fun i => (e i).option) v) :
    WordTime x (fun i => [truthBit (v i ∈ touch (c i) (u i))]) := by
  refine ((field.inOrb field.one hu hv).truthOr (field.inOrb hc hu hv)).congr
    (fun _ => rfl) ?_
  intro i
  simp only [touch, Finset.mem_union]

#print axioms FieldTime.good
#print axioms FieldTime.inOrb
#print axioms FieldTime.inTouch

end Andreev.Bit
