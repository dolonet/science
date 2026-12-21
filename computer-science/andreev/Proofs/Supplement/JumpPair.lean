import JumpArrays
import JumpRows
import JumpTwo

namespace Andreev.Trace.Jump
open Polynomial Andreev.Bit

variable {K T Y : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [AddCommGroup Y] [Module (ZMod p) Y]
  {h D k : ℕ} {x : T → K} {U : Submodule (ZMod p) (T → Y)}
  (d : Core p h D x U)

theorem Core.both_on [DecidableEq K] (hq : Fintype.card K = p^h) (V Z : Finset K)
    (rows : ∀ t, x t ∈ V) (disjoint : Disjoint V Z) (cap : k = Z.card + D)
    (test : ∀ P : K[X], P.natDegree ≤ D →
      (Pass p h d.C (d.M * P) ↔ ∀ z ∈ V, P.eval z ∈ linearAllowed p h d.C d.M z)) :
    ∃ e : TwoCaps p k x (fun v : ↥U => v.val),
      e.S = paddedRow V Z (linearAllowed p h d.C d.M) ∧
      (∀ v, (e.low v).val = rootProduct Z * (d.encode v).val) ∧
      ∀ v a, (e.high (v,a)).val = rootProduct Z * d.raw v a := by
  subst k
  obtain ⟨lo,_,lo_eq⟩ :=
    exact_linear_padding d.C d.M x V Z rows disjoint (rfl : Z.card + D = _) test
  obtain ⟨hi,hi_eq,coeff⟩ := d.high hq test
  let L := rootProduct Z
  let S := linearAllowed p h d.C d.M
  let low : ↥U ≃ Fit (Z.card+D) (paddedRow V Z S) := d.encode.trans lo
  let high : (↥U × K) ≃ Fit (Z.card+D+1) (paddedRow V Z S) := hi.trans (paddingEquiv V Z disjoint S (D+1))
  let decodeAt (t : T) (z : K) := d.η ((z / L.eval (x t)) / d.M.eval (x t)^(p-1))
  have low_eq (v : ↥U) : (low v).val = L * (d.encode v).val := lo_eq _
  have high_eq (v : ↥U) (a : K) : (high (v,a)).val = L * d.raw v a :=
    congrArg (L * ·) (hi_eq v a)
  have nz (t : T) : L.eval (x t) ≠ 0 := fun hz =>
    Finset.disjoint_left.mp disjoint (rows t) ((eval_rootProduct_eq_zero_iff Z (x t)).mp hz)
  refine ⟨⟨paddedRow V Z S,decodeAt,low,high,?_,?_,?_,?_,?_⟩,rfl,low_eq,high_eq⟩
  · intro v t
    dsimp only [decodeAt]
    rw [low_eq,eval_mul,mul_div_cancel_left₀ _ (nz t),d.read]
  · intro v a t
    dsimp only [decodeAt]
    rw [high_eq,eval_mul,mul_div_cancel_left₀ _ (nz t),d.raw_read]
  · intro v
    rw [high_eq,low_eq,d.raw_zero]
  · intro v a
    exact (padded_top Z (rfl : Z.card + D = _) (hi (v,a)).property.1).trans (coeff v a)
  · intro v a b t
    rw [high_eq,high_eq,eval_mul,eval_mul,d.raw_agree]

theorem Core.both [Fintype T] (hq : Fintype.card K = p^h) (hd : D ≤ k)
    (room : h*(D+1) + Fintype.card T + k ≤ Fintype.card K) :
    ∃ (e : TwoCaps p k x (fun v : ↥U => v.val)) (L : K[X]),
      (∀ v, (e.low v).val = L * (d.encode v).val) ∧
      ∀ v a, (e.high (v,a)).val = L * d.raw v a := by
  classical
  obtain ⟨V,Z,rows,disjoint,cap,test⟩ := common_rows hq d.C d.M x hd room
  obtain ⟨e,_,lo,hi⟩ := d.both_on hq V Z rows disjoint cap test
  exact ⟨e,rootProduct Z,lo,hi⟩

#print axioms Andreev.Trace.Jump.Core.both_on
#print axioms Andreev.Trace.Jump.Core.both

end Andreev.Trace.Jump
