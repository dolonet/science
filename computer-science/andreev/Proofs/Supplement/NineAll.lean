import NineSites
import NineScale
import NineCutoff
import NineWords
import NineExtra
import JumpChosen
import Mathlib.FieldTheory.Finite.GaloisField

namespace Andreev.Trace.Nine

open Polynomial Andreev.Bit Andreev.Trace.Jump DG285.Plane

variable {K : Type} [Field K] [Fintype K] [CharP K 3] [Algebra (ZMod 3) K]

abbrev Inputs := {v : ↥Space // ∀ t, allow t (v.val t)}

/-- Both counts concern the very same lists, with exactly 142 independent
tests including the two readings, and three separate zero rows. -/
theorem example_counts [DecidableEq K] (hq : Fintype.card K = 3^9) {c : K}
    (hc : (minpoly (ZMod 3) c).natDegree = 9) :
    johnson (Fintype.card K) = 18 ∧
    ∃ (d : Core 3 9 15 (sites c) Space) (V Z : Finset K)
      (e : TwoCaps 3 18 (sites c) (fun v : ↥Space => v.val))
      (f : TwoCaps 3 18 (sites c) (fun v : Inputs => v.val.val)),
      V.card = 142 ∧ Z.card = 3 ∧ Disjoint V Z ∧ (∀ t, sites c t ∈ V) ∧
      (∀ a : K → ZMod 3, ∃ v : Bounded K 3 15,
        ∀ i ∈ V, traceTests 9 15 d.C d.M v i = algebraMap (ZMod 3) K (a i)) ∧
      e.S = paddedRow V Z (linearAllowed 3 9 d.C d.M) ∧
      f.S = constrained e.S (sites c) e.read allow ∧
      Nat.card (Fit 18 f.S) = 2 ∧ Nat.card (Fit 19 f.S) = 39366 := by
  obtain ⟨_,⟨d⟩⟩ := at_sites hq hc
  obtain ⟨V,rows,card,free,test⟩ := d.chosen hq (by decide) (by decide)
  rw [dimension] at card
  obtain ⟨Z,disjoint,z,_⟩ := exists_padding V (linearAllowed 3 9 d.C d.M)
    (show 15 ≤ 18 by decide) (by omega)
  obtain ⟨e,lists,_,_⟩ := d.both_on hq V Z rows disjoint (show 18 = Z.card+15 by omega) test
  obtain ⟨f,eq⟩ := e.restrict allow
  have two : Nat.card (Fit 18 f.S) = 2 := (Nat.card_congr f.low.symm).trans count
  refine ⟨hq.symm ▸ cutoff,d,V,Z,e,f,by omega,z,disjoint,rows,free,lists,eq,two,?_⟩
  exact f.count.trans (by rw [two,hq]; decide)

/-- An instance with no hypotheses on the field. -/
theorem realized :
    ∃ S : GaloisField 3 9 → Set (GaloisField 3 9),
      Nat.card (Fit 18 S) = 2 ∧ Nat.card (Fit 19 S) = 39366 := by
  classical
  have hq := GaloisField.card 3 9 (by decide)
  obtain ⟨c,hc⟩ := degree_nine hq
  obtain ⟨_,_,_,_,_,f,_,_,_,_,_,_,_,two,many⟩ := example_counts hq hc
  exact ⟨f.S,two,many⟩

#print axioms Andreev.Trace.Nine.example_counts
#print axioms Andreev.Trace.Nine.realized

end Andreev.Trace.Nine
