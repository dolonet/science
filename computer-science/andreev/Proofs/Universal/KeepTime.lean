import AffineFamily
import ReflectionList
import RoutePredicate

namespace Andreev.Bit

open Andreev.Two Andreev.Two.Affine

abbrev affineSitesNumber {X U : Type} (e : Numbering X) (z : Numbering U) :
    Numbering (AllSites X U) := e.sum (z.sum z)

abbrev affineMapsNumber {J E : Type} (j : Numbering J) (b : Numbering E) :
    Numbering (Family J E) := j.sum ((Numbering.bool.prod Numbering.bool).sum b)

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {F X U J E : I → Type} [∀ i, Field (F i)] [∀ i, Fintype (X i)] [∀ i, DecidableEq (F i)]
  {f : ∀ i, Numbering (F i)} {e : ∀ i, Numbering (X i)} {z : ∀ i, Numbering (U i)}
  {j : ∀ i, Numbering (J i)} {b : ∀ i, Numbering (E i)}
  {u : ∀ i, X i ↪ F i} {p : ∀ i, Option (F i)} {v : ∀ i, F i}

theorem SizeTime.affineSites (xs : SizeTime x e) (us : SizeTime x z) :
    SizeTime x (fun i => affineSitesNumber (e i) (z i)) :=
  xs.sum (us.sum us)

theorem SizeTime.affineMaps (js : SizeTime x j) (es : SizeTime x b) :
    SizeTime x (fun i => affineMapsNumber (j i) (b i)) := by
  have two : SizeTime x (fun _ => Numbering.bool) := WordTime.fixed x (marks 2)
  exact js.sum ((two.prod two).sum es)

/-- The membership test uses the original sites, even when p is an
auxiliary address of the larger system. -/
theorem FieldTime.keep (h : FieldTime x f) (xs : SizeTime x e)
    (hu : MapTime x e f (fun i a => u i a))
    (hp : ValueTime x (fun i => (f i).option) p) (hv : ValueTime x f v) :
    ValueTime x f (fun i => Andreev.Two.Affine.keep (u i) (p i) (v i)) := by
  have test : TestTime x e (fun i a => p i = some (u i a)) := by
    refine TestTime.build _ xs ?_
    intro T B _ y s a env ha
    exact (hp.pull s env).eq ((hu.pull s env).apply (h.size.pull s env) ha).some
  simpa only [Andreev.Two.Affine.keep, truthBit_iff] using ValueTime.cond (test.any xs) hv h.zero

#print axioms SizeTime.affineSites
#print axioms SizeTime.affineMaps
#print axioms FieldTime.keep

end Andreev.Bit
