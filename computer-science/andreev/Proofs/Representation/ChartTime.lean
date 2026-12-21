import ChooseFactors
import FactorReadout

namespace Andreev.Bit

open Polynomial Andreev.CubicFiber Multiplicative Matrix
open scoped BigOperators

variable {I : Type*} {A : Type} {E T : I → Type}
  [∀ i, Field (E i)] [∀ i, Fintype (T i)]
  {χ : ∀ i, (E i)ˣ →* Multiplicative (ZMod 3)}
  {y : ∀ i, T i → E i} {e : ∀ i, T i}
  {V : ∀ i, Submodule (ZMod 3) (T i → ZMod 3)}
  [Fintype A] {x : I → List A} {z : ∀ i, Numbering (E i)}
  {B : ∀ i, FactorBasis (y i) (e i) (V i) (χ i)}

/-- Read off the digits by solving the character expansion for the row labels. -/
theorem FactorTime.digits (h : FactorTime x z B) (field : FieldTime x z)
    (char : CharTime x z χ) {t : ∀ i, Numbering (T i)}
    (rows : SizeTime x t) (addr : MapTime x t z y) (anchor : ValueTime x t e)
    {δ : ∀ i, T i → ZMod 3} (labels : MapTime x t (fun _ => colorNum) δ)
    (mem : ∀ i, δ i ∈ V i) (φ : Fin 3 ≃ ZMod 3) {d : ∀ i, Fin (B i).n → Fin 3}
    (eq : ∀ i a, δ i a = δ i (e i) + ∑ j, φ (d i j) * toAdd (χ i ((B i).val j a))) :
    MapTime x (fun i => Numbering.fin (B i).n) (fun _ => Numbering.fin 3) d := by
  let M (i : I) : Matrix (T i) (Fin (B i).n) (ZMod 3) :=
    fun a j => toAdd (χ i ((B i).val j a))
  have cols : SizeTime x (fun i => Numbering.fin (B i).n) := h.count
  have matrix : MatrixTime x t (fun i => Numbering.fin (B i).n) (fun _ => colorNum) M := by
    refine MatrixTime.build M rows cols colorTimeField.size ?_
    intro J G _ w s a j env ha hj
    have f := field.pull s env
    have row := (addr.pull s env).apply f.size ha
    have values := (h.values.pull s env).apply f.size f.size hj row
    refine ((char.pull s env).apply values).congr (fun _ => rfl) ?_
    intro k
    dsimp only [M]
    rw [← (B (s k)).eval, charValue_unit]
  have pivot := labels.apply colorTimeField.size anchor
  let rhs (i : I) (a : T i) := δ i a - δ i (e i)
  have rhsTime : MapTime x t (fun _ => colorNum) rhs := by
    refine MapTime.build rhs rows colorTimeField.size ?_
    intro J G _ w s a env ha
    exact colorTimeField.sub ((labels.pull s env).apply colorTimeField.size ha)
      (pivot.pull s env)
  have solution : MapTime x (fun i => Numbering.fin (B i).n) (fun _ => colorNum)
      (fun i j => φ (d i j)) := by
    refine matrix.uniqueSolution rows cols colorTimeField rhsTime ?_
    intro i c
    have characterize : M i *ᵥ c = rhs i ↔
        ∀ a, δ i a = δ i (e i) + ∑ j, c j * toAdd (χ i ((B i).val j a)) := by
      rw [show (M i *ᵥ c = rhs i) ↔ (∀ a, (M i *ᵥ c) a = rhs i a) from
        ⟨fun h => congrFun h, fun h => funext h⟩]
      apply forall_congr'
      intro a
      simp only [Matrix.mulVec, dotProduct, M, rhs, mul_comm (c _)]
      rw [eq_sub_iff_add_eq]
      exact ⟨fun h => h.symm.trans (add_comm _ _), fun h => (h.trans (add_comm _ _)).symm⟩
    constructor
    · intro hc
      exact ((B i).expansion (δ i)).mp (mem i) |>.unique (characterize.mp hc) (eq i)
    · rintro rfl
      exact characterize.mpr (eq i)
  have digitsSize : SizeTime x (fun _ => Numbering.fin 3) := WordTime.fixed x _
  have decode : MapTime x (fun _ => colorNum) (fun _ => Numbering.fin 3)
      (fun _ => φ.symm) := WordTime.fixed x _
  have decoded := decode.comp solution cols colorTimeField.size digitsSize
  have decode_eq : (fun i => φ.symm ∘ fun j => φ (d i j)) = d := by
    funext i j
    exact φ.symm_apply_apply (d i j)
  rwa [decode_eq] at decoded

#print axioms FactorTime.digits

end Andreev.Bit
