import Turns
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.Ring

namespace Andreev.Word

open Polynomial
open scoped Classical

variable {K : Type} [Field K]

private def liftWalk (c : K) : List Bool → (K × K) → K × K
  | [], p => p
  | b :: w, p => move (if b then c else 1) (liftWalk c w p)

private theorem liftWalk_ne_zero {c : K} (hc : c ≠ 0) (w : List Bool)
    {p : K × K} (hp : p ≠ 0) : liftWalk c w p ≠ 0 := by
  induction w with
  | nil => exact hp
  | cons b w ih =>
    let a := if b then c else 1
    let q := liftWalk c w p
    have ha : a ≠ 0 := by cases b <;> simp [a, hc]
    intro h
    change move a q = 0 at h
    have h₁ : a ^ 2 * q.2 = 0 := congrArg Prod.fst h
    have h₂ : a * q.2 - q.1 = 0 := congrArg Prod.snd h
    have hq₂ : q.2 = 0 := (mul_eq_zero.mp h₁).resolve_left (pow_ne_zero _ ha)
    have hq₁ : q.1 = 0 := by simpa [hq₂] using h₂
    exact ih (Prod.ext hq₁ hq₂)

private theorem point_liftWalk {c : K} (hc : c ≠ 0) (w : List Bool)
    {p : K × K} (hp : p ≠ 0) : point (liftWalk c w p) = walk c w (point p) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have ha : (if b then c else 1) ≠ 0 := by cases b <;> simp [hc]
    rw [liftWalk, point_move ha (liftWalk_ne_zero hc w hp), ih]
    rfl

private def linearAt (p q : K × K) (x : K) : K × K :=
  (p.1 * x + q.1, p.2 * x + q.2)

private theorem liftWalk_columns (c : K) (w : List Bool) (x : K) :
    liftWalk c w (x, 1) =
      linearAt (liftWalk c w (1, 0)) (liftWalk c w (0, 1)) x := by
  induction w with
  | nil => simp [liftWalk, linearAt]
  | cons b w ih =>
    simp only [liftWalk, ih]
    apply Prod.ext <;> simp only [move, linearAt] <;> ring

private theorem point_eq_iff_cross_eq_zero {p q : K × K} (hp : p ≠ 0) (hq : q ≠ 0) :
    point p = point q ↔ cross p q = 0 := by
  by_cases hp₂ : p.2 = 0 <;> by_cases hq₂ : q.2 = 0
  · simp [point, cross, hp₂, hq₂]
  · have hp₁ : p.1 ≠ 0 := fun h => hp (Prod.ext h hp₂)
    simp [point, cross, hp₂, hq₂, hp₁]
  · have hq₁ : q.1 ≠ 0 := fun h => hq (Prod.ext h hq₂)
    simp [point, cross, hp₂, hq₂, hq₁]
  · simp [point, cross, hp₂, hq₂, sub_eq_zero, div_eq_div_iff hp₂ hq₂]

private noncomputable def agreementPoly (p q r s : K × K) : K[X] :=
  monomial 2 (cross p r) +
    monomial 1 (p.1 * s.2 + q.1 * r.2 - r.1 * q.2 - s.1 * p.2) + C (cross q s)

private theorem eval_agreementPoly (p q r s : K × K) (x : K) :
    (agreementPoly p q r s).eval x = cross (linearAt p q x) (linearAt r s x) := by
  simp only [agreementPoly, eval_add, eval_monomial, eval_C, pow_one, cross, linearAt]
  ring

private theorem coeff_agreementPoly (p q r s : K × K) :
    (agreementPoly p q r s).coeff 2 = cross p r := by
  simp [agreementPoly, coeff_monomial, coeff_C]

private theorem agreementPoly_degree (p q r s : K × K) :
    (agreementPoly p q r s).natDegree ≤ 2 := by
  have h₁ : (monomial 1 (p.1 * s.2 + q.1 * r.2 - r.1 * q.2 - s.1 * p.2)).natDegree ≤ 1 :=
    natDegree_monomial_le _
  have h₂ : (monomial 2 (cross p r)).natDegree ≤ 2 := natDegree_monomial_le _
  exact (natDegree_add_le_of_le (natDegree_add_le_of_le h₂ h₁)
    (natDegree_C (cross q s)).le).trans (by decide)

private theorem agreementPoly_degree_of_cross_zero (p q r s : K × K)
    (h : cross p r = 0) : (agreementPoly p q r s).natDegree ≤ 1 := by
  simp only [agreementPoly, h, map_zero, zero_add]
  exact (natDegree_add_le_of_le (natDegree_monomial_le _)
    (natDegree_C (cross q s)).le).trans (by decide)

/-- Distinct projective maps given by words agree at at most two points. -/
theorem walk_agreement {K : Type} [Field K] [Fintype K] {c : K} (hc : c ≠ 0)
    {w v : List Bool} (hd : walk c w ≠ walk c v) :
    (Finset.univ.filter fun z : Option K => walk c w z = walk c v z).card ≤ 2 := by
  let p := liftWalk c w (1, 0)
  let q := liftWalk c w (0, 1)
  let r := liftWalk c v (1, 0)
  let s := liftWalk c v (0, 1)
  let P := agreementPoly p q r s
  have hn : point ((1, 0) : K × K) = none := by simp [point]
  have hbase : ((1, 0) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.fst h)
  have hinf : walk c w none = walk c v none ↔ cross p r = 0 := by
    rw [← hn, ← point_liftWalk hc w hbase, ← point_liftWalk hc v hbase]
    exact point_eq_iff_cross_eq_zero (liftWalk_ne_zero hc w hbase) (liftWalk_ne_zero hc v hbase)
  have hfinite (x : K) : walk c w (some x) = walk c v (some x) ↔ P.eval x = 0 := by
    have hx : point ((x, 1) : K × K) = some x := by simp [point]
    have hnonzero : ((x, 1) : K × K) ≠ 0 := fun h => one_ne_zero (congrArg Prod.snd h)
    rw [← hx, ← point_liftWalk hc w hnonzero, ← point_liftWalk hc v hnonzero]
    rw [point_eq_iff_cross_eq_zero (liftWalk_ne_zero hc w hnonzero)
      (liftWalk_ne_zero hc v hnonzero)]
    rw [liftWalk_columns c w x, liftWalk_columns c v x]
    dsimp only [P]
    rw [eval_agreementPoly]
  have hP : P ≠ 0 := by
    intro hz
    apply hd
    funext z
    cases z with
    | none =>
      apply hinf.mpr
      simpa only [P, coeff_agreementPoly, coeff_zero] using
        congrArg (fun Q : K[X] => Q.coeff 2) hz
    | some x => exact (hfinite x).mpr (by rw [hz, eval_zero])
  let A := Finset.univ.filter fun z : Option K => walk c w z = walk c v z
  have hcount : A.eraseNone.card ≤ P.natDegree := by
    calc
      _ ≤ P.roots.toFinset.card := by
        apply Finset.card_le_card
        intro x hx
        rw [Finset.mem_eraseNone, Finset.mem_filter] at hx
        rw [Multiset.mem_toFinset, mem_roots hP, IsRoot.def]
        exact (hfinite x).mp hx.2
      _ ≤ Multiset.card P.roots := Multiset.toFinset_card_le _
      _ ≤ P.natDegree := card_roots' _
  change A.card ≤ 2
  by_cases hnone : none ∈ A
  · have hcross := hinf.mp (Finset.mem_filter.mp hnone).2
    have hdegree : P.natDegree ≤ 1 := agreementPoly_degree_of_cross_zero p q r s hcross
    rw [← Finset.insert_eq_of_mem hnone, ← Finset.insertNone_eraseNone, Finset.card_insertNone]
    omega
  · calc
      A.card = (A.erase none).card := by rw [Finset.erase_eq_of_not_mem hnone]
      _ = A.eraseNone.card := by rw [← Finset.map_some_eraseNone, Finset.card_map]
      _ ≤ P.natDegree := hcount
      _ ≤ 2 := agreementPoly_degree p q r s

#print axioms walk_agreement

end Andreev.Word
