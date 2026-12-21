import TwoCoordinatesBasis
import Mathlib.RingTheory.Polynomial.Basic

namespace Andreev.Two

open Polynomial

variable {F K : Type} [Field F] [Field K] [Fintype F] [Fintype K] [Algebra F K]

theorem SquareField.split_poly (q : SquareField F K) {β : K}
    (hβ : q.σ β ≠ β) {l : ℕ} (Z : Polynomial K) (h : Z ∈ degreeLT K l) :
    ∃ f g : Polynomial F, f ∈ degreeLT F l ∧ g ∈ degreeLT F l ∧
      Z = g.map (algebraMap F K) + C β * f.map (algebraMap F K) := by
  let coordinates (i : Fin l) := q.coords hβ (Z.coeff i)
  let f := (degreeLTEquiv F l).symm fun i => (coordinates i).1
  let g := (degreeLTEquiv F l).symm fun i => (coordinates i).2
  refine ⟨f, g, f.property, g.property, ?_⟩
  ext i
  simp only [coeff_add, coeff_C_mul, coeff_map]
  by_cases hi : i < l
  · have hf : (f : Polynomial F).coeff i = (coordinates ⟨i, hi⟩).1 :=
      congrFun ((degreeLTEquiv F l).apply_symm_apply _) ⟨i, hi⟩
    have hg : (g : Polynomial F).coeff i = (coordinates ⟨i, hi⟩).2 :=
      congrFun ((degreeLTEquiv F l).apply_symm_apply _) ⟨i, hi⟩
    rw [hf, hg, ← q.coords_symm hβ]
    exact ((q.coords hβ).symm_apply_apply _).symm
  · have hz := (degree_lt_iff_coeff_zero Z l).mp (mem_degreeLT.mp h) i (Nat.le_of_not_lt hi)
    have hf := (degree_lt_iff_coeff_zero (↑f : Polynomial F) l).mp
      (mem_degreeLT.mp f.property) i (Nat.le_of_not_lt hi)
    have hg := (degree_lt_iff_coeff_zero (↑g : Polynomial F) l).mp
      (mem_degreeLT.mp g.property) i (Nat.le_of_not_lt hi)
    simp [hz, hf, hg]

theorem SquareField.join_lt (β : K) {l : ℕ} {f g : Polynomial F}
    (hf : f ∈ degreeLT F l) (hg : g ∈ degreeLT F l) :
    g.map (algebraMap F K) + C β * f.map (algebraMap F K) ∈ degreeLT K l := by
  simp only [mem_degreeLT, degree_lt_iff_coeff_zero] at hf hg ⊢
  intro i hi
  simp [coeff_add, coeff_C_mul, coeff_map, hf i hi, hg i hi]

theorem SquareField.join_injective (q : SquareField F K) {β : K}
    (hβ : q.σ β ≠ β) {f g f' g' : Polynomial F}
    (h : g.map (algebraMap F K) + C β * f.map (algebraMap F K) =
      g'.map (algebraMap F K) + C β * f'.map (algebraMap F K)) :
    f = f' ∧ g = g' := by
  have coefficients (i : ℕ) : (f.coeff i, g.coeff i) = (f'.coeff i, g'.coeff i) := by
    apply (q.coords hβ).symm.injective
    simp only [q.coords_symm hβ]
    simpa only [coeff_add, coeff_C_mul, coeff_map] using
      congrArg (fun p : Polynomial K => p.coeff i) h
  exact ⟨Polynomial.ext fun i => congrArg Prod.fst (coefficients i),
    Polynomial.ext fun i => congrArg Prod.snd (coefficients i)⟩

#print axioms SquareField.split_poly
#print axioms SquareField.join_lt
#print axioms SquareField.join_injective

end Andreev.Two
