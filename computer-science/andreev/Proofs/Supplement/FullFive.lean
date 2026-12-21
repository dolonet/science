import NearSum
import Mathlib.Data.ZMod.Basic

namespace Andreev.FullRows

open Andreev.Projection
open scoped BigOperators

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : Fact (1 < 5) := ⟨by decide⟩

/-- The marked row has value minus one. Every other row has a binary list. -/
def FiveLists (t : ZMod 5) (y : ZMod 5 → ZMod 5) : Prop :=
  y t = -1 ∧ ∀ x, x ≠ t → y x = 0 ∨ y x = 1

def FiveValues (t : ZMod 5) :=
  {y : ZMod 5 → ZMod 5 // FiveLists t y ∧ (∑ x, y x) = 0}

def FiveFits (t : ZMod 5) (f : BoundedPolynomial (ZMod 5) 3) : Prop :=
  FiveLists t (fun x => f.val.eval x)

def fivePoint (t a x : ZMod 5) : ZMod 5 :=
  if x = t then -1 else if x = a then 1 else 0

private theorem fivePoint_values (t : ZMod 5) (a : {x : ZMod 5 // x ≠ t}) :
    FiveLists t (fivePoint t a) ∧ (∑ x, fivePoint t a x) = 0 := by
  constructor
  · refine ⟨by simp [fivePoint], fun x hx => ?_⟩
    by_cases h : x = (a : ZMod 5) <;> simp [fivePoint, hx, h, a.property]
  · have h (x : ZMod 5) :
        fivePoint t a x = (if x = t then -1 else 0) +
          (if x = (a : ZMod 5) then 1 else 0) := by
      by_cases hx : x = t
      · subst x
        simp [fivePoint, Ne.symm a.property]
      · simp [fivePoint, hx]
    simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    decide

private theorem fivePoint_injective (t : ZMod 5) :
    Function.Injective (fun a : {x : ZMod 5 // x ≠ t} => fivePoint t a) := by
  intro a b hab
  apply Subtype.ext
  by_contra h
  have he := congrFun hab a.val
  simp [fivePoint, a.property, h] at he

private theorem fivePoint_surjective (t : ZMod 5) (y : FiveValues t) :
    ∃ a : {x : ZMod 5 // x ≠ t}, fivePoint t a = y.val := by
  let rows := (Finset.univ : Finset (ZMod 5)).erase t
  let ones := rows.filter fun x => y.val x = 1
  have hrows : rows.card = 4 := by
    simp [rows, Finset.card_erase_of_mem, ZMod.card]
  have hbound : ones.card ≤ 4 :=
    (Finset.card_filter_le rows _).trans_eq hrows
  have hunmarked := Finset.sum_erase_add (s := Finset.univ) y.val (Finset.mem_univ t)
  change (∑ x ∈ rows, y.val x) + y.val t = ∑ x, y.val x at hunmarked
  rw [y.property.1.1, y.property.2, ← sub_eq_add_neg, sub_eq_zero] at hunmarked
  have hsum : (∑ _x ∈ ones, (1 : ZMod 5)) = ∑ x ∈ rows, y.val x := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxt : x ≠ t := (Finset.mem_erase.mp hx).1
    rcases y.property.1.2 x hxt with h | h <;> simp [h, zero_ne_one]
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hunmarked] at hsum
  have hcard := congrArg ZMod.val hsum
  rw [ZMod.val_natCast, ZMod.val_one, Nat.mod_eq_of_lt (by omega)] at hcard
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hcard
  have ha_mem : a ∈ ones := by simp [ha]
  have hat := (Finset.mem_erase.mp (Finset.mem_filter.mp ha_mem).1).1
  refine ⟨⟨a, hat⟩, funext fun x => ?_⟩
  by_cases hxt : x = t
  · simp [fivePoint, hxt, y.property.1.1]
  · by_cases hxa : x = a
    · simp [fivePoint, hxt, hxa, hat, (Finset.mem_filter.mp ha_mem).2]
    · have hzero : y.val x = 0 := by
        rcases y.property.1.2 x hxt with h | h
        · exact h
        · have hx : x ∈ ones :=
            Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hxt, Finset.mem_univ _⟩, h⟩
          simp [ha, hxa] at hx
      simp [fivePoint, hxt, hxa, hzero]

/-- Passing row words are indexed by the position of their unique one. -/
noncomputable def fiveValuesEquiv (t : ZMod 5) :
    {a : ZMod 5 // a ≠ t} ≃ FiveValues t :=
  Equiv.ofBijective (fun a => ⟨fivePoint t a, fivePoint_values t a⟩) (by
    constructor
    · intro a b h
      exact fivePoint_injective t (congrArg Subtype.val h)
    · intro y
      obtain ⟨a, ha⟩ := fivePoint_surjective t y
      exact ⟨a, Subtype.ext ha⟩)

private theorem fiveSumRule (y : ZMod 5 → ZMod 5) :
    (∑ x, y x) = 0 ↔
      ∃! f : BoundedPolynomial (ZMod 5) 3, ∀ x, f.val.eval x = y x := by
  simpa only [ZMod.card] using Andreev.NearTable.sum_rule y

private theorem fiveDegree : 3 < Fintype.card (ZMod 5) := by
  rw [ZMod.card]
  decide

private noncomputable def fiveEvalEquiv (t : ZMod 5) :
    {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f} ≃ FiveValues t :=
  Equiv.ofBijective
    (fun f : {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f} =>
      (⟨fun x => f.val.val.eval x, f.property, (fiveSumRule _).mpr
        ⟨f.val, fun _ => rfl, fun g hg =>
          boundedPolynomial_eval_injective 3 fiveDegree (funext hg)⟩⟩ : FiveValues t))
    (by
      constructor
      · intro f g h
        exact Subtype.ext
          (boundedPolynomial_eval_injective 3 fiveDegree (congrArg Subtype.val h))
      · intro y
        obtain ⟨f, hf⟩ := ((fiveSumRule _).mp y.property.2).exists
        refine ⟨⟨f, ?_⟩, Subtype.ext (funext hf)⟩
        change FiveLists t (fun x => f.val.eval x)
        rw [funext hf]
        exact y.property.1)

/-- The sum rule lifts the classification of row words to bounded polynomials. -/
noncomputable def fivePolynomialsEquiv (t : ZMod 5) :
    {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f} ≃ {a : ZMod 5 // a ≠ t} :=
  (fiveEvalEquiv t).trans (fiveValuesEquiv t).symm

theorem five_count (t : ZMod 5) :
    Nat.card {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f} = 4 := by
  rw [Nat.card_congr (fivePolynomialsEquiv t), Nat.card_eq_fintype_card,
    Fintype.card_subtype, Finset.filter_ne']
  simp [Finset.card_erase_of_mem, ZMod.card]

private theorem three_other_positions :
    ∀ t x : ZMod 5, ∃ a b c : ZMod 5,
      a ≠ t ∧ b ≠ t ∧ c ≠ t ∧
        a ≠ x ∧ b ≠ x ∧ c ≠ x ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c := by decide

private theorem eval_fivePolynomialsEquiv_symm (t : ZMod 5)
    (a : {a : ZMod 5 // a ≠ t}) (x : ZMod 5) :
    ((fivePolynomialsEquiv t).symm a).val.val.eval x = fivePoint t a x := by
  change (fiveEvalEquiv t ((fiveEvalEquiv t).symm (fiveValuesEquiv t a))).val x = _
  rw [Equiv.apply_symm_apply]
  rfl

/-- Every row has a fiber containing three distinct passing polynomials. -/
theorem five_row_triple (t x : ZMod 5) :
    ∃ f g h : {f : BoundedPolynomial (ZMod 5) 3 // FiveFits t f},
      f ≠ g ∧ f ≠ h ∧ g ≠ h ∧
        f.val.val.eval x = g.val.val.eval x ∧ f.val.val.eval x = h.val.val.eval x := by
  obtain ⟨a, b, c, hat, hbt, hct, hax, hbx, hcx, hab, hac, hbc⟩ :=
    three_other_positions t x
  let e := (fivePolynomialsEquiv t).symm
  let u : {a : ZMod 5 // a ≠ t} := ⟨a, hat⟩
  let v : {a : ZMod 5 // a ≠ t} := ⟨b, hbt⟩
  let w : {a : ZMod 5 // a ≠ t} := ⟨c, hct⟩
  have distinct (i j : {a : ZMod 5 // a ≠ t}) (hij : i.val ≠ j.val) :
      e i ≠ e j :=
    fun heq => hij (congrArg Subtype.val (e.injective heq))
  have ev (i : {a : ZMod 5 // a ≠ t}) (hi : i.val ≠ x) :
      (e i).val.val.eval x = (if x = t then -1 else 0) := by
    rw [eval_fivePolynomialsEquiv_symm]
    simp [fivePoint, Ne.symm hi]
  exact ⟨e u, e v, e w, distinct u v hab, distinct u w hac, distinct v w hbc,
    (ev u hax).trans (ev v hbx).symm, (ev u hax).trans (ev w hcx).symm⟩

end Andreev.FullRows

#print axioms Andreev.FullRows.fiveValuesEquiv
#print axioms Andreev.FullRows.fivePolynomialsEquiv
#print axioms Andreev.FullRows.five_count
#print axioms Andreev.FullRows.five_row_triple
