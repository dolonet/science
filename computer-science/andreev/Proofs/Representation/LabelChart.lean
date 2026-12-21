import OrderedProducts

/-! Digit coordinates for the label functions with a prescribed anchor. -/

open Andreev.CubicFiber Multiplicative
open scoped BigOperators

namespace Andreev.Digits

/-- A split factor contributes its exponent minus one. -/
def splitDigitEquiv : Fin 3 ≃ ZMod 3 where
  toFun c := (c.val : ZMod 3) - 1
  invFun a := ⟨(a + 1).val, ZMod.val_lt _⟩
  left_inv c := by
    apply Fin.ext
    change (((c.val : ZMod 3) - 1) + 1).val = c.val
    simp [ZMod.val_natCast_of_lt c.isLt]
  right_inv a := by
    change (((a + 1).val : ZMod 3) - 1) = a
    simp

@[simp] theorem splitDigitEquiv_apply (c : Fin 3) :
    splitDigitEquiv c = (c.val : ZMod 3) - 1 := rfl

/-- A conjugate pair contributes one minus the representative's exponent. -/
def nonsplitDigitEquiv : Fin 3 ≃ ZMod 3 where
  toFun c := 1 - (c.val : ZMod 3)
  invFun a := ⟨(1 - a).val, ZMod.val_lt _⟩
  left_inv c := by
    apply Fin.ext
    change (1 - (1 - (c.val : ZMod 3))).val = c.val
    simp [ZMod.val_natCast_of_lt c.isLt]
  right_inv a := by
    change (1 - ((1 - a).val : ZMod 3)) = a
    simp

@[simp] theorem nonsplitDigitEquiv_apply (c : Fin 3) :
    nonsplitDigitEquiv c = 1 - (c.val : ZMod 3) := rfl

variable {E T : Type*} [Field E] [Fintype T]

/-- Every digit choice gives a unique label function, and every label function
in the basis submodule with the prescribed anchor arises this way. -/
theorem exists_label_chart {y : T → E} {e : T} {V : Submodule (ZMod 3) (T → ZMod 3)}
    {χ : Eˣ →* Multiplicative (ZMod 3)} (B : FactorBasis y e V χ)
    (b : ZMod 3) (φ : Fin 3 ≃ ZMod 3) :
    ∃ F : (Fin B.n → Fin 3) ≃ {δ : T → ZMod 3 // δ ∈ V ∧ δ e = b},
      ∀ c t, (F c).val t = b + ∑ i, φ (c i) * toAdd (χ (B.val i t)) := by
  let col (i : Fin B.n) (t : T) := toAdd (χ (B.val i t))
  let total := Fintype.total (ZMod 3) (ZMod 3) col
  have total_apply (a : Fin B.n → ZMod 3) (t : T) :
      total a t = ∑ i, a i * col i t := by
    simp only [total, Fintype.total_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  have total_injective : Function.Injective total := by
    change Function.Injective (Fintype.total (ZMod 3) (ZMod 3) col)
    rw [← Finsupp.total_eq_fintype_total]
    exact B.independent.injective_total.comp (Finsupp.linearEquivFunOnFinite _ _ _).symm.injective
  have col_anchor (i : Fin B.n) : col i e = 0 := by
    have hv : B.val i e = 1 := Units.ext ((B.eval i e).trans (B.anchor i))
    simp [col, hv]
  let label (a : Fin B.n → ZMod 3) (t : T) := b + total a t
  have label_apply (a : Fin B.n → ZMod 3) (t : T) :
      label a t = b + ∑ i, a i * col i t := congrArg (b + ·) (total_apply a t)
  have label_anchor (a : Fin B.n → ZMod 3) : label a e = b := by
    simp [label_apply, col_anchor]
  have label_injective : Function.Injective label := by
    intro a a' h
    apply total_injective
    funext t
    exact add_left_cancel (congrFun h t)
  have label_mem (a : Fin B.n → ZMod 3) : label a ∈ V := by
    apply (B.expansion _).mpr
    change ∃! a', ∀ t, label a t = label a e + ∑ i, a' i * col i t
    refine ⟨a, fun t => by rw [label_anchor, ← label_apply], ?_⟩
    intro a' h
    apply label_injective
    funext t
    rw [label_apply a' t, ← label_anchor a]
    exact (h t).symm
  let forward (c : Fin B.n → Fin 3) : {δ : T → ZMod 3 // δ ∈ V ∧ δ e = b} :=
    ⟨label (fun i => φ (c i)), label_mem _, label_anchor _⟩
  have forward_bijective : Function.Bijective forward := by
    constructor
    · intro c c' h
      have ha := label_injective (congrArg Subtype.val h)
      exact funext fun i => φ.injective (congrFun ha i)
    · intro δ
      obtain ⟨a, ha, _⟩ := (B.expansion δ.val).mp δ.property.1
      refine ⟨fun i => φ.symm (a i), Subtype.ext (funext fun t => ?_)⟩
      change label (fun i => φ (φ.symm (a i))) t = δ.val t
      rw [label_apply, ha t, δ.property.2]
      simp only [φ.apply_symm_apply, col]
  exact ⟨Equiv.ofBijective forward forward_bijective, fun c t => label_apply _ t⟩

#print axioms splitDigitEquiv
#print axioms splitDigitEquiv_apply
#print axioms nonsplitDigitEquiv
#print axioms nonsplitDigitEquiv_apply
#print axioms exists_label_chart

end Andreev.Digits
