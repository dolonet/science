import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.GroupWithZero.Units.Basic
import Mathlib.Data.ZMod.Defs
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! # The common sign and the anchor edge

Once the quadratic has split into polynomial roots, the same ordering applies
at every address. The anchor chooses the ordering, and the edge differences
determine a normalized coloring on a connected graph.
-/

namespace DG285.Sign

open Polynomial

private theorem eq_or_eq_of_sum_prod {R : Type*} [CommRing R] [NoZeroDivisors R]
    {a b c d : R} (hs : a + b = c + d) (hp : a * b = c * d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hf : (a - c) * (a - d) = 0 := by
    calc
      _ = a ^ 2 - (c + d) * a + c * d := by ring
      _ = 0 := by rw [← hs, ← hp]; ring
  rcases mul_eq_zero.mp hf with h | h
  · have hac := sub_eq_zero.mp h
    exact Or.inl ⟨hac, add_left_cancel (hac ▸ hs)⟩
  · have had := sub_eq_zero.mp h
    rw [add_comm c d] at hs
    exact Or.inr ⟨had, add_left_cancel (had ▸ hs)⟩

variable {E : Type*} [Field E]

/-- Ordered polynomial roots of the quadratic with trace Z and product W². -/
@[ext]
structure Roots (W Z : E[X]) where
  first : E[X]
  second : E[X]
  sum_eq : first + second = Z
  prod_eq : first * second = W ^ 2

namespace Roots

variable {W Z : E[X]}

def swap (r : Roots W Z) : Roots W Z where
  first := r.second
  second := r.first
  sum_eq := (add_comm _ _).trans r.sum_eq
  prod_eq := (mul_comm _ _).trans r.prod_eq

/-- The two possibilities are identities in the polynomial ring. -/
theorem eq_or_swap (r s : Roots W Z) : s = r ∨ s = r.swap := by
  rcases eq_or_eq_of_sum_prod (s.sum_eq.trans r.sum_eq.symm)
      (s.prod_eq.trans r.prod_eq.symm) with h | h
  · exact Or.inl (Roots.ext _ _ h.1 h.2)
  · exact Or.inr (Roots.ext _ _ h.1 h.2)

private theorem eval_prod (r : Roots W Z) (x : E) :
    r.first.eval x * r.second.eval x = W.eval x ^ 2 := by
  simpa only [eval_mul, eval_pow] using congrArg (eval x) r.prod_eq

/-- The quotient of the first root value by W, as an element of Eˣ. -/
def ratio (r : Roots W Z) (x : E) (hw : W.eval x ≠ 0) : Eˣ :=
  Units.mk0 (r.first.eval x / W.eval x)
    (div_ne_zero (left_ne_zero_of_mul (by rw [r.eval_prod]; exact pow_ne_zero 2 hw)) hw)

theorem swap_ratio (r : Roots W Z) (x : E) (hw : W.eval x ≠ 0) :
    r.swap.ratio x hw = (r.ratio x hw)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  apply Units.ext
  simp only [Units.val_mul, Units.val_one, ratio, Units.val_mk0, swap]
  rw [← mul_div_mul_comm, mul_comm (r.second.eval x), r.eval_prod, ← pow_two]
  exact div_self (pow_ne_zero 2 hw)

variable {Address : Type*} (χ : Eˣ →* Multiplicative (ZMod 3))
variable (address : Address → E) (hw : ∀ a, W.eval (address a) ≠ 0)

/-- The character readout of the globally ordered pair at each address. -/
def difference (r : Roots W Z) (a : Address) : ZMod 3 :=
  Multiplicative.toAdd (χ (r.ratio (address a) (hw a)))

theorem swap_difference (r : Roots W Z) :
    ∀ a, r.swap.difference χ address hw a = -r.difference χ address hw a := by
  intro a
  simp only [difference, swap_ratio, map_inv, toAdd_inv]

theorem difference_eq_or_neg (r s : Roots W Z) :
    (∀ a, s.difference χ address hw a = r.difference χ address hw a) ∨
    (∀ a, s.difference χ address hw a = -r.difference χ address hw a) := by
  rcases r.eq_or_swap s with h | h
  · exact Or.inl (fun _ => by rw [h])
  · exact Or.inr (h.symm ▸ r.swap_difference χ address hw)

/-- A tested local value gives the same readout up to sign as the global roots. -/
theorem local_difference (r : Roots W Z) (a : Address) (u : Eˣ)
    (htest : Z.eval (address a) =
      W.eval (address a) * ((u : E) + ↑(u⁻¹ : Eˣ))) :
    r.difference χ address hw a = Multiplicative.toAdd (χ u) ∨
      r.difference χ address hw a = -Multiplicative.toAdd (χ u) := by
  let x := address a
  have hs : r.first.eval x + r.second.eval x =
      W.eval x * (u : E) + W.eval x * ↑(u⁻¹ : Eˣ) := by
    rw [← eval_add, r.sum_eq, htest, mul_add]
  have hp : r.first.eval x * r.second.eval x =
      (W.eval x * (u : E)) * (W.eval x * ↑(u⁻¹ : Eˣ)) := by
    rw [r.eval_prod, mul_mul_mul_comm, pow_two]
    simp [← Units.val_mul]
  have hratio (v : Eˣ) (hv : r.first.eval x = W.eval x * (v : E)) :
      r.ratio x (hw a) = v := by
    apply Units.ext
    rw [ratio, Units.val_mk0, hv, mul_div_cancel_left₀ _ (hw a)]
  rcases eq_or_eq_of_sum_prod hs hp with h | h
  · exact Or.inl (congrArg (fun v => Multiplicative.toAdd (χ v)) (hratio u h.1))
  · exact Or.inr (by rw [difference, hratio u⁻¹ h.1, map_inv, toAdd_inv])

private theorem eq_one_or_eq_neg_one (z : ZMod 3) (hz : z ≠ 0) :
    z = 1 ∨ z = -1 := by
  change Fin 3 at z
  fin_cases z
  · exact False.elim (hz rfl)
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A nonzero edge readout chooses exactly one ordering, with anchor value 1. -/
theorem anchor_unique (r : Roots W Z) (anchor : Address)
    (ha : r.difference χ address hw anchor ≠ 0) :
    ∃! s : Roots W Z, s.difference χ address hw anchor = 1 := by
  have hdistinct : (-1 : ZMod 3) ≠ 1 := by decide
  rcases eq_one_or_eq_neg_one _ ha with hp | hm
  · refine ⟨r, hp, ?_⟩
    intro s hs
    rcases r.eq_or_swap s with h | h
    · exact h
    · rw [h, r.swap_difference, hp] at hs
      exact False.elim (hdistinct hs)
  · refine ⟨r.swap, ?_, ?_⟩
    · change r.swap.difference χ address hw anchor = 1
      rw [r.swap_difference, hm, neg_neg]
    · intro s hs
      rcases r.eq_or_swap s with h | h
      · rw [h, hm] at hs
        exact False.elim (hdistinct hs)
      · exact h

/-- The nonzero character test on the anchor edge suffices to choose the order. -/
theorem anchor_unique_of_test (r : Roots W Z) (anchor : Address) (u : Eˣ)
    (htest : Z.eval (address anchor) =
      W.eval (address anchor) * ((u : E) + ↑(u⁻¹ : Eˣ)))
    (hu : Multiplicative.toAdd (χ u) ≠ 0) :
    ∃! s : Roots W Z, s.difference χ address hw anchor = 1 := by
  apply r.anchor_unique χ address hw anchor
  rcases r.local_difference χ address hw anchor u htest with h | h
  · exact h ▸ hu
  · intro hz
    exact hu (neg_eq_zero.mp (h.symm.trans hz))

end Roots

section Coloring

variable {Vertex Edge : Type*} (tail head : Edge → Vertex)

/-- Each edge is traversable in either direction when checking reachability. -/
def Adjacent (u v : Vertex) : Prop :=
  ∃ e, (tail e = u ∧ head e = v) ∨ (tail e = v ∧ head e = u)

/-- Given an edge labeling, at most one coloring realizes it with base color zero. -/
theorem coloring_unique (base : Vertex)
    (connected : ∀ v, Relation.ReflTransGen (Adjacent tail head) base v)
    (δ : Edge → ZMod 3) {f g : Vertex → ZMod 3} (hf : f base = 0) (hg : g base = 0)
    (hfδ : ∀ e, f (head e) - f (tail e) = δ e)
    (hgδ : ∀ e, g (head e) - g (tail e) = δ e) : f = g := by
  funext v
  induction connected v with
  | refl => exact hf.trans hg.symm
  | tail _ step ih =>
    obtain ⟨e, h | h⟩ := step
    · have hdiff := (hfδ e).trans (hgδ e).symm
      rw [h.1, h.2, ih] at hdiff
      exact sub_left_inj.mp hdiff
    · have hdiff := (hfδ e).trans (hgδ e).symm
      rw [h.1, h.2, ih] at hdiff
      exact sub_right_inj.mp hdiff

/-- Realizability for either orientation suffices for a unique ordered pair
and coloring with the two anchor vertices pinned to 0 and 1. -/
theorem anchored_coloring {W Z : E[X]} (χ : Eˣ →* Multiplicative (ZMod 3))
    (address : Edge → E) (hw : ∀ e, W.eval (address e) ≠ 0)
    (r : Roots W Z) (anchor : Edge)
    (connected : ∀ v, Relation.ReflTransGen (Adjacent tail head) (tail anchor) v)
    (ha : r.difference χ address hw anchor ≠ 0)
    (f : Vertex → ZMod 3)
    (hf : ∀ e, f (head e) - f (tail e) = r.difference χ address hw e) :
    ∃! result : Roots W Z × (Vertex → ZMod 3),
      result.2 (tail anchor) = 0 ∧ result.2 (head anchor) = 1 ∧
        ∀ e, result.2 (head e) - result.2 (tail e) =
          result.1.difference χ address hw e := by
  obtain ⟨s, hs, hsuniq⟩ := r.anchor_unique χ address hw anchor ha
  have hex : ∃ g : Vertex → ZMod 3, g (tail anchor) = 0 ∧
      ∀ e, g (head e) - g (tail e) = s.difference χ address hw e := by
    rcases r.eq_or_swap s with h | h
    · refine ⟨fun v => f v - f (tail anchor), sub_self _, fun e => ?_⟩
      rw [h, ← hf]
      ring
    · refine ⟨fun v => f (tail anchor) - f v, sub_self _, fun e => ?_⟩
      rw [h, r.swap_difference, ← hf]
      ring
  obtain ⟨g, hg, hgδ⟩ := hex
  have hg1 : g (head anchor) = 1 := by
    simpa only [hg, sub_zero, hs] using hgδ anchor
  refine ⟨(s, g), ⟨hg, hg1, hgδ⟩, ?_⟩
  rintro ⟨t, k⟩ ⟨hk, hk1, hkδ⟩
  have ht : t = s := by
    apply hsuniq
    change k (tail anchor) = 0 at hk
    change k (head anchor) = 1 at hk1
    simpa only [hk, hk1, sub_zero] using (hkδ anchor).symm
  subst t
  exact congrArg (Prod.mk s) (coloring_unique tail head (tail anchor) connected _ hk hg hkδ hgδ)

end Coloring

#print axioms Roots.eq_or_swap
#print axioms Roots.swap_ratio
#print axioms Roots.difference_eq_or_neg
#print axioms Roots.local_difference
#print axioms Roots.anchor_unique
#print axioms Roots.anchor_unique_of_test
#print axioms coloring_unique
#print axioms anchored_coloring

end DG285.Sign
