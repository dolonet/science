import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

open Polynomial
open scoped BigOperators

namespace Andreev.CubicFiber

variable {E : Type*} [Field E]

/-- The numerator, denominator and pencil for the cubic fibers. -/
noncomputable def F (a : E) : E[X] := X ^ 3 - C (3 * a ^ 2) * X + C (a ^ 3)

noncomputable def G (a : E) : E[X] := X * (X - C a)

noncomputable def Q (a t : E) : E[X] := F a - C t * G a

@[simp] theorem eval_Q (a t x : E) :
    (Q a t).eval x = x ^ 3 - 3 * a ^ 2 * x + a ^ 3 - t * (x * (x - a)) := by
  simp [Q, F, G]

private theorem Q_coeff_degree (a t : E) : (Q a t).natDegree = 3 ∧ (Q a t).coeff 3 = 1 := by
  let L : E[X] := -C (3 * a ^ 2) * X + C (a ^ 3) - C t * G a
  have he : Q a t = X ^ 3 + L := by simp [Q, F, L]; ring
  have hL : L.natDegree ≤ 2 := by
    have hu : (-C (3 * a ^ 2) * (X : E[X])).natDegree ≤ 0 + 1 :=
      natDegree_mul_le_of_le (by rw [natDegree_neg, natDegree_C]) natDegree_X_le
    have hv : (G a).natDegree ≤ 1 + 1 :=
      natDegree_mul_le_of_le natDegree_X_le (natDegree_X_sub_C_le a)
    have hA : (-C (3 * a ^ 2) * X + C (a ^ 3)).natDegree ≤ 2 := by
      rw [natDegree_add_C]
      exact hu.trans (by decide)
    have hB : (C t * G a).natDegree ≤ 2 := natDegree_mul_le_of_le (natDegree_C _).le hv
    simpa only [max_self] using natDegree_sub_le_of_le hA hB
  rw [he]
  refine ⟨?_, ?_⟩
  · rw [natDegree_add_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa only [natDegree_X_pow] using hL.trans_lt (by decide : 2 < 3)
  · rw [coeff_add, coeff_X_pow_self, coeff_eq_zero_of_natDegree_lt (hL.trans_lt (by decide)), add_zero]

@[simp] theorem natDegree_Q (a t : E) : (Q a t).natDegree = 3 :=
  (Q_coeff_degree a t).1

theorem degree_Q (a t : E) : (Q a t).degree = 3 := by
  have hm := monic_of_natDegree_le_of_coeff_eq_one 3 (natDegree_Q a t).le (Q_coeff_degree a t).2
  rw [degree_eq_natDegree hm.ne_zero, natDegree_Q]
  rfl

theorem monic_Q (a t : E) : (Q a t).Monic :=
  monic_of_natDegree_le_of_coeff_eq_one 3 (natDegree_Q a t).le (Q_coeff_degree a t).2

noncomputable def tau (a x : E) : E := a ^ 2 / (a - x)

noncomputable def phi (a x : E) : E :=
  (x ^ 3 - 3 * a ^ 2 * x + a ^ 3) / (x * (x - a))

theorem tau_ne_zero {a x : E} (ha : a ≠ 0) (hx : x ≠ a) : tau a x ≠ 0 :=
  div_ne_zero (pow_ne_zero _ ha) (sub_ne_zero.mpr hx.symm)

theorem tau_ne_a {a x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a) : tau a x ≠ a := by
  intro he
  have hh := (div_eq_iff (sub_ne_zero.mpr hx.symm)).mp he
  apply mul_ne_zero ha hx₀
  linear_combination hh

private theorem a_sub_tau {a x : E} (hx : x ≠ a) :
    a - tau a x = -a * x / (a - x) := by
  unfold tau
  field_simp [sub_ne_zero.mpr hx.symm]
  ring

theorem tau_tau {a x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a) :
    tau a (tau a x) = a * (x - a) / x := by
  change a ^ 2 / (a - tau a x) = a * (x - a) / x
  rw [a_sub_tau hx]
  field_simp [ha, hx₀, sub_ne_zero.mpr hx.symm, mul_ne_zero (neg_ne_zero.mpr ha) hx₀]
  ring

theorem tau_tau_tau {a x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a) :
    tau a (tau a (tau a x)) = x := by
  rw [tau_tau ha hx₀ hx]
  have hsub : a - a * (x - a) / x = a ^ 2 / x := by
    field_simp [hx₀]
    ring
  rw [tau, hsub, div_div_eq_mul_div]
  exact mul_div_cancel_left₀ x (pow_ne_zero _ ha)

theorem phi_eq_sum {a x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a) :
    phi a x = x + tau a x + tau a (tau a x) := by
  rw [tau_tau ha hx₀ hx, phi, tau]
  field_simp [hx₀, sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]
  ring

theorem eval_Q_eq_zero_iff {a t x : E} (hx₀ : x ≠ 0) (hx : x ≠ a) :
    (Q a t).eval x = 0 ↔ phi a x = t := by
  rw [eval_Q, phi, div_eq_iff (mul_ne_zero hx₀ (sub_ne_zero.mpr hx)), sub_eq_zero, mul_comm t]

theorem phi_tau {a x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a) :
    phi a (tau a x) = phi a x := by
  rw [phi_eq_sum ha (tau_ne_zero ha hx) (tau_ne_a ha hx₀ hx), tau_tau_tau ha hx₀ hx,
    phi_eq_sum ha hx₀ hx]
  ac_rfl

/-- The values move by a cube along the orbit, without requiring the values to be nonzero. -/
theorem eval_Q_tau {a t x : E} (hx : x ≠ a) :
    (Q a t).eval (tau a x) = (a / (x - a)) ^ 3 * (Q a t).eval x := by
  simp only [eval_Q, tau]
  field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr hx.symm]
  ring

theorem eval_Q_tau_ratio {a t x : E} (hx : x ≠ a) (hn : (Q a t).eval x ≠ 0) :
    (Q a t).eval (tau a x) / (Q a t).eval x = (a / (x - a)) ^ 3 :=
  (div_eq_iff hn).mpr (eval_Q_tau hx)

theorem eval_Q_tau_tau_ratio {a t x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a)
    (hn : (Q a t).eval x ≠ 0) :
    (Q a t).eval (tau a (tau a x)) / (Q a t).eval x =
      (a / (tau a x - a) * (a / (x - a))) ^ 3 := by
  apply (div_eq_iff hn).mpr
  rw [eval_Q_tau (tau_ne_a ha hx₀ hx), eval_Q_tau hx, mul_pow, mul_assoc]

theorem irreducible_Q_of_no_root {a t : E} (no_root : ∀ x, (Q a t).eval x ≠ 0) :
    Irreducible (Q a t) := by
  have hne : Q a t ≠ 1 := by
    intro he
    have h := congrArg natDegree he
    simp at h
  apply ((monic_Q a t).irreducible_iff_lt_natDegree_lt hne).mpr
  intro P hm hd hdiv
  have hd1 : P.natDegree = 1 := by
    rw [natDegree_Q, Finset.mem_Ioc] at hd
    omega
  rw [hm.eq_X_add_C hd1, ← sub_neg_eq_add, ← C_neg] at hdiv
  exact no_root _ (dvd_iff_isRoot.mp hdiv)

private theorem tau_tau_ne_tau {a x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a)
    (hm : tau a x ≠ x) : tau a (tau a x) ≠ tau a x := by
  intro he
  have hh := congrArg (tau a) he
  rw [tau_tau_tau ha hx₀ hx, he] at hh
  exact hm hh.symm

private theorem tau_tau_ne_self {a x : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a)
    (hm : tau a x ≠ x) : tau a (tau a x) ≠ x := by
  intro he
  have hh := congrArg (tau a) he
  rw [tau_tau_tau ha hx₀ hx] at hh
  exact hm hh.symm

/-- A nonfixed point outside the two poles determines exactly one
three-point fiber. The root condition also excludes the poles. -/
theorem eval_Q_eq_zero_iff_orbit {a x u : E} (ha : a ≠ 0) (hx₀ : x ≠ 0) (hx : x ≠ a)
    (hm : tau a x ≠ x) :
    (Q a (phi a x)).eval u = 0 ↔
      u = x ∨ u = tau a x ∨ u = tau a (tau a x) := by
  classical
  let y := tau a x
  let z := tau a y
  let O : Finset E := {x, y, z}
  have hyx : y ≠ x := hm
  have hzy : z ≠ y := tau_tau_ne_tau ha hx₀ hx hm
  have hzx : z ≠ x := tau_tau_ne_self ha hx₀ hx hm
  have hy₀ : y ≠ 0 := tau_ne_zero ha hx
  have hya : y ≠ a := tau_ne_a ha hx₀ hx
  have hφy : phi a y = phi a x := phi_tau ha hx₀ hx
  have hφz : phi a z = phi a x := (phi_tau ha hy₀ hya).trans hφy
  have hroot : ∀ v ∈ O, (Q a (phi a x)).eval v = 0 := by
    intro v hv
    simp only [O, Finset.mem_insert, Finset.mem_singleton] at hv
    rcases hv with rfl | rfl | rfl
    · exact (eval_Q_eq_zero_iff hx₀ hx).mpr rfl
    · exact (eval_Q_eq_zero_iff hy₀ hya).mpr hφy
    · exact (eval_Q_eq_zero_iff (tau_ne_zero ha hya) (tau_ne_a ha hy₀ hya)).mpr hφz
  suffices h : (Q a (phi a x)).eval u = 0 ↔ u ∈ O by
    simpa only [O, y, z, Finset.mem_insert, Finset.mem_singleton] using h
  refine ⟨?_, hroot u⟩
  intro hr
  by_contra hu
  have hcard : O.card = 3 := by simp [O, hyx.symm, hzx.symm, hzy.symm]
  have hle : (insert u O).card ≤ (Q a (phi a x)).natDegree := by
    apply card_le_degree_of_subset_roots
    intro v hv
    exact (mem_roots (monic_Q _ _).ne_zero).mpr
      ((Finset.mem_insert.mp (Finset.mem_def.mpr hv)).elim (fun h => h.symm ▸ hr) (hroot v))
  rw [Finset.card_insert_of_not_mem hu, hcard, natDegree_Q] at hle
  omega

section Counting

variable [Fintype E] [DecidableEq E]

private def regular (a : E) : Finset E := (Finset.univ.erase a).erase 0

private theorem mem_regular {a x : E} : x ∈ regular a ↔ x ≠ 0 ∧ x ≠ a := by
  simp [regular]

private theorem regular_card {a : E} (ha : a ≠ 0) :
    (regular a).card = Fintype.card E - 2 := by
  rw [regular, Finset.card_erase_of_mem (by simp [Ne.symm ha]), Finset.card_erase_of_mem (by simp),
    Finset.card_univ, Nat.sub_sub]

private theorem fixed_card_le (a : E) :
    ((regular a).filter fun x => tau a x = x).card ≤ 2 := by
  let P : E[X] := X ^ 2 - C a * X + C (a ^ 2)
  have hP : P.natDegree ≤ 2 := by
    have hlin : (C a * (X : E[X])).natDegree ≤ 0 + 1 :=
      natDegree_mul_le_of_le (natDegree_C _).le natDegree_X_le
    rw [show P = _ + C (a ^ 2) from rfl, natDegree_add_C]
    exact (natDegree_sub_le_of_le (le_of_eq (natDegree_X_pow 2)) hlin).trans (by decide)
  have hne : P ≠ 0 := by
    have hcoeff : P.coeff 2 = 1 := by
      simp only [P, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow_self, coeff_X, coeff_C]
      simp
    intro hz
    simp [hz] at hcoeff
  apply le_trans (card_le_degree_of_subset_roots ?_) hP
  intro x hx
  obtain ⟨hxD, hf⟩ := Finset.mem_filter.mp (Finset.mem_def.mpr hx)
  have he := (div_eq_iff (sub_ne_zero.mpr (mem_regular.mp hxD).2.symm)).mp hf
  apply (mem_roots hne).mpr
  change P.eval x = 0
  simp only [P, eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_C]
  linear_combination he

private theorem moved_card_image_le {a : E} (ha : a ≠ 0) :
    let M := (regular a).filter (fun x => tau a x ≠ x)
    3 * (M.image (phi a)).card ≤ M.card := by
  let M := (regular a).filter (fun x => tau a x ≠ x)
  change 3 * (M.image (phi a)).card ≤ M.card
  have move {x : E} (hx : x ∈ M) : tau a x ∈ M := by
    obtain ⟨hxD, hxmov⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx₀, hxa⟩ := mem_regular.mp hxD
    exact Finset.mem_filter.mpr
      ⟨mem_regular.mpr ⟨tau_ne_zero ha hxa, tau_ne_a ha hx₀ hxa⟩,
        tau_tau_ne_tau ha hx₀ hxa hxmov⟩
  have hthree : ∀ t ∈ M.image (phi a), 3 ≤ (M.filter fun x => phi a x = t).card := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hxD, hxmov⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx₀, hxa⟩ := mem_regular.mp hxD
    let y := tau a x
    let z := tau a y
    have hy : y ∈ M := move hx
    have hz : z ∈ M := move hy
    have hyx : y ≠ x := hxmov
    have hzy : z ≠ y := (Finset.mem_filter.mp hy).2
    have hzx : z ≠ x := tau_tau_ne_self ha hx₀ hxa hxmov
    have hφy : phi a y = phi a x := phi_tau ha hx₀ hxa
    have hφz : phi a z = phi a x :=
      (phi_tau ha (tau_ne_zero ha hxa) (tau_ne_a ha hx₀ hxa)).trans hφy
    have hsub : ({z, y, x} : Finset E) ⊆ M.filter (fun u => phi a u = phi a x) := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl
      · exact Finset.mem_filter.mpr ⟨hz, hφz⟩
      · exact Finset.mem_filter.mpr ⟨hy, hφy⟩
      · exact Finset.mem_filter.mpr ⟨hx, rfl⟩
    simpa [hzy, hzx, hyx] using Finset.card_le_card hsub
  calc
    3 * (M.image (phi a)).card = ∑ _t ∈ M.image (phi a), (3 : ℕ) := by
      simp [Nat.mul_comm]
    _ ≤ ∑ t ∈ M.image (phi a), (M.filter fun x => phi a x = t).card := Finset.sum_le_sum hthree
    _ = M.card := (Finset.card_eq_sum_card_image (phi a) M).symm

/-- At least two thirds of the parameters, with the stated endpoint
correction, give irreducible cubic fibers. -/
theorem exists_irreducible_cubics {a : E} (ha : a ≠ 0) :
    ∃ S : Finset E, 2 * Fintype.card E - 2 ≤ 3 * S.card ∧
      ∀ t ∈ S, Irreducible (Q a t) := by
  let D := regular a
  let M := D.filter (fun x => tau a x ≠ x)
  let N := D.filter (fun x => tau a x = x)
  let V := D.image (phi a)
  have hsplit : N.card + M.card = D.card :=
    Finset.filter_card_add_filter_neg_card_eq_card (s := D) (fun x => tau a x = x)
  have hpart : V ⊆ N.image (phi a) ∪ M.image (phi a) := by
    intro t ht
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp ht
    by_cases h : tau a x = x
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, h⟩))
    · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hx, h⟩))
  have hV : V.card ≤ N.card + (M.image (phi a)).card :=
    ((Finset.card_le_card hpart).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right Finset.card_image_le _)
  have hN : N.card ≤ 2 := fixed_card_le a
  have hM : 3 * (M.image (phi a)).card ≤ M.card := moved_card_image_le ha
  have hD : D.card = Fintype.card E - 2 := regular_card ha
  have hQ : 2 ≤ Fintype.card E := Fintype.one_lt_card
  have hVbound : 3 * V.card ≤ Fintype.card E + 2 := by omega
  let S := Finset.univ \ V
  have hS : S.card + V.card = Fintype.card E :=
    Finset.card_sdiff_add_card_eq_card (Finset.subset_univ V)
  refine ⟨S, by omega, ?_⟩
  intro t ht
  apply irreducible_Q_of_no_root
  intro x he
  have hx₀ : x ≠ 0 := by
    intro hx
    subst x
    exact pow_ne_zero 3 ha (by simpa using he)
  have hxa : x ≠ a := by
    intro hx
    subst x
    have hEval : (Q a t).eval a = -(a ^ 3) := by rw [eval_Q]; ring
    exact (neg_ne_zero.mpr (pow_ne_zero 3 ha)) (hEval.symm.trans he)
  have hφ := (eval_Q_eq_zero_iff hx₀ hxa).mp he
  exact (Finset.mem_sdiff.mp ht).2 (Finset.mem_image.mpr ⟨x, mem_regular.mpr ⟨hx₀, hxa⟩, hφ⟩)

end Counting

#print axioms degree_Q
#print axioms eval_Q
#print axioms phi_eq_sum
#print axioms phi_tau
#print axioms eval_Q_eq_zero_iff_orbit
#print axioms eval_Q_tau_ratio
#print axioms eval_Q_tau_tau_ratio
#print axioms exists_irreducible_cubics

end Andreev.CubicFiber
