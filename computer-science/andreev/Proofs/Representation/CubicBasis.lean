import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite

open scoped BigOperators

namespace Andreev.CubicFiber

/-- Subtract the value at the distinguished row from every entry of a column. -/
def normCol {T : Type*} (e : T) : (T → ZMod 3) →ₗ[ZMod 3] (T → ZMod 3) where
  toFun v x := v x - v e
  map_add' v w := funext fun x => add_sub_add_comm (v x) (w x) (v e) (w e)
  map_smul' c v := by
    funext x
    change c • v x - c • v e = c • (v x - v e)
    simp only [smul_eq_mul, mul_sub]

private theorem normCol_apply {T : Type*} (e : T) (v : T → ZMod 3) (x : T) :
    normCol e v x = v x - v e := rfl

/-- Select independent columns from a finite indexed family without identifying its indices. -/
private theorem select_columns {T J : Type*} [Fintype T] [Fintype J] (g : J → T → ZMod 3) :
    ∃ s : Finset J, LinearIndependent (ZMod 3) (fun j : s => g j) ∧
      Submodule.span (ZMod 3) (Set.range fun j : s => g j) =
        Submodule.span (ZMod 3) (Set.range g) := by
  classical
  obtain ⟨b, hb, hspan, hind⟩ := exists_linearIndependent (ZMod 3) (Set.range g)
  let pick (v : b) : J := Classical.choose (hb v.property)
  have hp (v : b) : g (pick v) = v := Classical.choose_spec (hb v.property)
  let s : Finset J := Finset.univ.image pick
  let index (v : b) : s := ⟨pick v, Finset.mem_image.mpr ⟨v, Finset.mem_univ _, rfl⟩⟩
  have hbij : Function.Bijective index := by
    refine ⟨?_, ?_⟩
    · intro v w h
      apply Subtype.ext
      simpa only [hp] using congrArg (fun j : s => g j) h
    · intro j
      obtain ⟨v, _, h⟩ := Finset.mem_image.mp j.property
      exact ⟨v, Subtype.ext h⟩
  let ib := Equiv.ofBijective index hbij
  have hfamily : (fun j : s => g j) = (fun v : b => (v : T → ZMod 3)) ∘ ib.symm := by
    funext j
    have hj : index (ib.symm j) = j := ib.apply_symm_apply j
    calc
      g j = g (pick (ib.symm j)) := congrArg (fun k : s => g k) hj.symm
      _ = (ib.symm j : T → ZMod 3) := hp (ib.symm j)
  refine ⟨s, ?_, ?_⟩
  · rw [hfamily, linearIndependent_equiv]
    exact hind
  · rw [hfamily, ← hspan]
    congr 1
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact (ib.symm j).property
    · intro hv
      exact ⟨ib ⟨v, hv⟩, congrArg Subtype.val (ib.symm_apply_apply ⟨v, hv⟩)⟩

/-- An independent family spanning the normalized columns gives unique coordinates
after fixing the constant term at the distinguished row. -/
theorem normalized_coordinates {T J C : Type*} [Fintype T] [Fintype J] [Fintype C]
    (e : T) (f : J → T → ZMod 3)
    (hone : (1 : T → ZMod 3) ∈ Submodule.span (ZMod 3) (Set.range f))
    (ix : C → J)
    (hind : LinearIndependent (ZMod 3) (fun j => normCol e (f (ix j))))
    (hspan : Submodule.span (ZMod 3) (Set.range (fun j => normCol e (f (ix j)))) =
      Submodule.span (ZMod 3) (Set.range (normCol e ∘ f))) :
    Fintype.card C < Fintype.card T ∧
      ∀ δ : T → ZMod 3, δ ∈ Submodule.span (ZMod 3) (Set.range f) ↔
        ∃! c : C → ZMod 3, ∀ x, δ x = δ e + ∑ j : C, c j * normCol e (f (ix j)) x := by
  classical
  let V := Submodule.span (ZMod 3) (Set.range f)
  let col (j : C) := normCol e (f (ix j))
  change LinearIndependent (ZMod 3) col at hind
  change Submodule.span (ZMod 3) (Set.range col) = _ at hspan
  have hmap : Submodule.span (ZMod 3) (Set.range col) = V.map (normCol e) := by
    rw [hspan, Set.range_comp, Submodule.map_span]
  refine ⟨?_, ?_⟩
  · have hker : Submodule.span (ZMod 3) (Set.range col) ≤
        LinearMap.ker (LinearMap.proj (R := ZMod 3) (φ := fun _ : T => ZMod 3) e) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨j, rfl⟩
      exact LinearMap.mem_ker.mpr (sub_self (f (ix j) e))
    have hnot : (1 : T → ZMod 3) ∉ Submodule.span (ZMod 3) (Set.range col) :=
      fun h => one_ne_zero (LinearMap.mem_ker.mp (hker h) : (1 : ZMod 3) = 0)
    have hdim := (hind.option hnot).fintype_card_le_finrank
    rw [Fintype.card_option, FiniteDimensional.finrank_pi] at hdim
    exact hdim
  · intro δ
    let total := Fintype.total (ZMod 3) (ZMod 3) col
    have htotal (c : C → ZMod 3) (x : T) : total c x = ∑ j : C, c j * col j x := by
      simp only [total, Fintype.total_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    have hcoord (c : C → ZMod 3) :
        (∀ x, δ x = δ e + ∑ j : C, c j * col j x) ↔ total c = normCol e δ := by
      constructor
      · intro hc
        funext x
        rw [htotal, normCol_apply, hc x, add_sub_cancel_left]
      · intro hc x
        rw [← htotal, hc, normCol_apply, add_comm, sub_add_cancel]
    change δ ∈ V ↔ ∃! c : C → ZMod 3, ∀ x, δ x = δ e + ∑ j : C, c j * col j x
    constructor
    · intro hδ
      have hδNorm : normCol e δ ∈ LinearMap.range total := by
        rw [Fintype.range_total, hmap]
        exact ⟨δ, hδ, rfl⟩
      obtain ⟨c, hc⟩ := hδNorm
      refine ⟨c, (hcoord c).mpr hc, ?_⟩
      intro c' hc'
      have hinj : Function.Injective total := by
        change Function.Injective (Fintype.total (ZMod 3) (ZMod 3) col)
        rw [← Finsupp.total_eq_fintype_total]
        exact hind.injective_total.comp (Finsupp.linearEquivFunOnFinite _ _ _).symm.injective
      exact hinj ((hcoord c').mp hc' |>.trans hc.symm)
    · rintro ⟨c, hc, _⟩
      have hcol (j : C) : col j ∈ V := by
        have hfj : f (ix j) ∈ V := Submodule.subset_span (Set.mem_range_self (ix j))
        have hnorm : col j = f (ix j) - (f (ix j) e) • (1 : T → ZMod 3) := by
          funext x
          simp only [col, normCol_apply, Pi.sub_apply, Pi.smul_apply, Pi.one_apply,
            smul_eq_mul, mul_one]
        rw [hnorm]
        exact V.sub_mem hfj (V.smul_mem _ hone)
      have hsum : total c ∈ V := V.sum_mem fun j _ => V.smul_mem (c j) (hcol j)
      have hδ : δ = δ e • (1 : T → ZMod 3) + total c := by
        funext x
        simpa only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, htotal]
          using hc x
      rw [hδ]
      exact V.add_mem (V.smul_mem _ hone) hsum

/-- With the constant column in the span, the selected normalized columns
give unique coordinates after fixing the coefficient of the constant column
to the value at the distinguished row. -/
theorem exists_normalized_column_basis {T J : Type*} [Fintype T] [Fintype J]
    (e : T) (f : J → T → ZMod 3)
    (hone : (1 : T → ZMod 3) ∈ Submodule.span (ZMod 3) (Set.range f)) :
    ∃ s : Finset J, LinearIndependent (ZMod 3) (fun j : s => normCol e (f j)) ∧
      s.card < Fintype.card T ∧
      ∀ δ : T → ZMod 3, δ ∈ Submodule.span (ZMod 3) (Set.range f) ↔
        ∃! c : s → ZMod 3, ∀ x, δ x = δ e + ∑ j : s, c j * normCol e (f j) x := by
  classical
  obtain ⟨s, hind, hspan⟩ := select_columns (normCol e ∘ f)
  obtain ⟨hcard, hcoords⟩ := normalized_coordinates e f hone (fun j : s => (j : J)) hind hspan
  refine ⟨s, hind, ?_, hcoords⟩
  simpa only [Fintype.card_coe] using hcard

#print axioms normCol
#print axioms normalized_coordinates
#print axioms exists_normalized_column_basis

end Andreev.CubicFiber
