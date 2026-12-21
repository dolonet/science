import WidthRows
import WidthDecay
import WidthOR
import WidthRatio

namespace Andreev.ListWidth

open Andreev.Network Andreev.Projection DG285.Plane

variable {K : Type} [Field K] [Fintype K] {n k : ℕ}

def lists (t : ReadableTable K k (@orWord n)) (x : K) : Finset K :=
  Finset.univ.filter (fun y => t.matrix x y = true)

theorem or_bound (hn : 1 ≤ n) (t : ReadableTable K k (@orWord n)) (H : ℕ) :
    ((narrow (lists t) H).card : ℝ) ≤
      H * ((k : ℝ) + (Fintype.card K : ℝ) / ((2 : ℝ)^n - 1)) := by
  classical
  let I := {x : Fin n → Bool // orWord x}
  letI : Nonempty I := or_pos hn
  let f : I ↪ BoundedPolynomial K k :=
    t.equiv.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have fit : ∀ i x, (f i).val.eval x ∈ lists t x := fun i x =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,(t.equiv.symm i).property x⟩
  have bound := narrow_bound (lists t) f fit H
  have hc : (Fintype.card I : ℝ) = (2 : ℝ)^n - 1 := by
    have pos : 1 ≤ 2^n := Nat.one_le_of_lt (by positivity)
    rw [show Fintype.card I = 2^n - 1 from or_card, Nat.cast_sub pos]
    push_cast
    rfl
  rw [← hc]
  exact bound.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (div_le_div_of_nonneg_right (sub_le_self _ (by positivity)) (by positivity)) _)
      (by positivity))

/-- Uniform in the field and the table for each polynomial order bound. -/
theorem or_limit (C d : ℕ) (ε : ℝ) (he : 0 < ε) :
    ∃ N : ℕ, ∀ {n : ℕ} (_ : N ≤ n) {K : Type} [Field K] [Fintype K]
      (_ : Fintype.card K ≤ C * n^d)
      (t : ReadableTable K (johnson (Fintype.card K)) (@orWord n)) (H : ℕ),
      ((narrow (lists t) H).card : ℝ) ≤ H * ((johnson (Fintype.card K) : ℝ) + ε) ∧
      ((H : ℝ) ≤ ε * Real.sqrt ((Fintype.card K : ℝ) * Real.logb 2 (Fintype.card K)) →
        ((narrow (lists t) H).card : ℝ) ≤ ε * Fintype.card K) := by
  obtain ⟨N,hN⟩ := decay C d (min ε (1/2)) (by positivity)
  refine ⟨max N 1,?_⟩
  intro n hn K _ _ hq t H
  have a := or_bound ((le_max_right _ _).trans hn) t H
  obtain ⟨left,right⟩ := le_min_iff.mp
    (hN n ((le_max_left _ _).trans hn) (Fintype.card K) hq)
  exact ⟨a.trans (mul_le_mul_of_nonneg_left (add_le_add_left left _) (by positivity)),
    fun h => (a.trans (mul_le_mul_of_nonneg_left (add_le_add_left right _)
      (by positivity))).trans (ratio Fintype.one_lt_card he h)⟩

#print axioms Andreev.ListWidth.or_bound
#print axioms Andreev.ListWidth.or_limit

end Andreev.ListWidth
