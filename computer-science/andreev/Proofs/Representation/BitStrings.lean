import OrbitWord
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

namespace Andreev.Word

open Polynomial
open scoped Classical

variable {K : Type} [Field K]

private theorem eval_bits (u : K) (w : List Bool) :
    (bits (X : K[X]) w).1.eval u = (bits u w).1 ∧
      (bits (X : K[X]) w).2.eval u = (bits u w).2 := by
  induction w with
  | nil => simp [bits]
  | cons b w ih =>
    cases b <;> simp [bits, block, rise, move, eval_sub, eval_mul, ih.1, ih.2]

private theorem bits_zero_snd (w : List Bool) : (bits (0 : K) w).2 = 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => cases b <;> simp [bits, block, rise, move, ih]

private theorem cross_block {R : Type} [CommRing R] (u : R) (b : Bool) (p q : R × R) :
    cross (block u b p) (block u b q) = u ^ 2 * cross p q := by
  cases b <;> simp [cross, block, rise, move] <;> ring

private theorem cross_bits_ne_zero {w v : List Bool} (hl : w.length = v.length)
    (hne : w ≠ v) : cross (bits (X : K[X]) w) (bits X v) ≠ 0 := by
  induction w generalizing v with
  | nil =>
    cases v <;> simp_all
  | cons b w ih =>
    cases v with
    | nil => simp at hl
    | cons d v =>
      by_cases h : b = d
      · subst d
        rw [bits, bits, cross_block]
        exact mul_ne_zero (pow_ne_zero _ X_ne_zero)
          (ih (Nat.succ.inj hl) (fun hw => hne (congrArg (List.cons b) hw)))
      · intro hp
        have h0 := congrArg (Polynomial.eval (0 : K)) hp
        simp only [cross, eval_sub, eval_mul, eval_bits, eval_zero] at h0
        cases b <;> cases d <;>
          simp_all [bits, cross, block, rise, move, bits_zero_snd]

private theorem bits_natDegree_le (w : List Bool) :
    (bits (X : K[X]) w).1.natDegree ≤ 2 * w.length ∧
      (bits (X : K[X]) w).2.natDegree ≤ 2 * w.length := by
  induction w with
  | nil => simp [bits]
  | cons b w ih =>
    let p : K[X] × K[X] := bits X w
    have hX : (X ^ 2 : K[X]).natDegree ≤ 2 := natDegree_X_pow_le 2
    have hX' : (X ^ 2 - X : K[X]).natDegree ≤ 2 := by
      have hlinear : (X : K[X]).natDegree ≤ 2 := natDegree_X_le.trans (by decide)
      simpa only [max_self] using natDegree_sub_le_of_le hX hlinear
    have h₁ : (X ^ 2 * p.1).natDegree ≤ 2 * (w.length + 1) := by
      exact (natDegree_mul_le_of_le hX ih.1).trans (by omega)
    have h₂ : (p.2 + (X ^ 2 - X) * p.1).natDegree ≤ 2 * (w.length + 1) := by
      have hq : p.2.natDegree ≤ 2 * (w.length + 1) := ih.2.trans (by omega)
      have hp : ((X ^ 2 - X) * p.1).natDegree ≤ 2 * (w.length + 1) :=
        (natDegree_mul_le_of_le hX' ih.1).trans (by omega)
      simpa only [max_self] using natDegree_add_le_of_le hq hp
    cases b with
    | false => exact ⟨h₁, h₂⟩
    | true =>
      simp only [bits, block, Bool.true_eq, if_true, move, rise, one_pow, one_mul,
        List.length_cons]
      exact ⟨h₂, by simpa only [max_self] using natDegree_sub_le_of_le h₂ h₁⟩

private theorem cross_eq_zero_of_point_eq {p q : K × K} (h : point p = point q) :
    cross p q = 0 := by
  by_cases hp : p.2 = 0 <;> by_cases hq : q.2 = 0
  · simp [cross, hp, hq]
  · simp [point, hp, hq] at h
  · simp [point, hp, hq] at h
  · have he : p.1 / p.2 = q.1 / q.2 := by simpa [point, hp, hq] using h
    exact sub_eq_zero.mpr ((div_eq_div_iff hp hq).mp he)

/-- Two distinct words of equal length collide at at most four parameters per bit. -/
theorem bit_collisions {K : Type} [Field K] [Fintype K] {w v : List Bool}
    (hl : w.length = v.length) (hne : w ≠ v) :
    (Finset.univ.filter (fun u : K => point (bits u w) = point (bits u v))).card ≤
      4 * w.length := by
  let P : K[X] := cross (bits X w) (bits X v)
  have hP : P ≠ 0 := cross_bits_ne_zero hl hne
  have hw := bits_natDegree_le (K := K) w
  have hv := bits_natDegree_le (K := K) v
  have hd : P.natDegree ≤ 4 * w.length := by
    have hp : ((bits (X : K[X]) w).1 * (bits (X : K[X]) v).2).natDegree ≤
        4 * w.length := (natDegree_mul_le_of_le hw.1 hv.2).trans (by omega)
    have hq : ((bits (X : K[X]) v).1 * (bits (X : K[X]) w).2).natDegree ≤
        4 * w.length := (natDegree_mul_le_of_le hv.1 hw.2).trans (by omega)
    simpa only [P, cross, max_self] using natDegree_sub_le_of_le hp hq
  calc
    _ ≤ P.roots.toFinset.card := by
      apply Finset.card_le_card
      intro u hu
      rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
      simpa only [P, cross, eval_mul, eval_sub, eval_bits] using
        cross_eq_zero_of_point_eq (Finset.mem_filter.mp hu).2
    _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
    _ ≤ P.natDegree := card_roots' _
    _ ≤ 4 * w.length := hd

#print axioms bit_collisions

end Andreev.Word
