import JumpCore
import JumpEquiv
import JumpShift

namespace Andreev.Trace.Jump
open Polynomial Andreev.Bit

variable {K T Y : Type} [Field K] [Fintype K] {p : ℕ} [Fact p.Prime] [CharP K p]
  [Algebra (ZMod p) K] [AddCommGroup Y] [Module (ZMod p) Y]
  {h D k : ℕ} {x : T → K} {U : Submodule (ZMod p) (T → Y)}
  (d : Core p h D x U)

noncomputable def Core.translated : (↥U × K) ≃ (↥U × K) where
  toFun w := (w.1 - d.offset w.2, w.2)
  invFun w := (w.1 + d.offset w.2, w.2)
  left_inv := fun w => by simp
  right_inv := fun w => by simp

noncomputable def Core.raw (v : ↥U) (a : K) :=
  (d.encode (v - d.offset a)).val + extra p d.M d.C a

theorem Core.raw_zero (v : ↥U) : d.raw v 0 = (d.encode v).val := by
  simp [Core.raw,Core.offset_zero,extra,(Fact.out : p.Prime).ne_zero]

theorem Core.raw_read (v : ↥U) (a : K) (t : T) :
    d.η ((d.raw v a).eval (x t) / d.M.eval (x t)^(p-1)) = v.val t := by
  rw [Core.raw,read_after_add d.η d.ℓ d.shift (d.agree t) (d.nz t),d.read]
  exact sub_add_cancel _ _

theorem Core.raw_agree (v : ↥U) (a : K) (b : ZMod p) (t : T) :
    (d.raw v (a + algebraMap (ZMod p) K b)).eval (x t) = (d.raw v a).eval (x t) := by
  rw [Core.raw,Core.raw,d.offset_prime,eval_add,eval_add,raw_prime_shift (d.agree t)]

theorem Core.high (hq : Fintype.card K = p^h) {V : Finset K}
    (test : ∀ P : K[X], P.natDegree ≤ D →
      (Pass p h d.C (d.M * P) ↔ ∀ z ∈ V, P.eval z ∈ linearAllowed p h d.C d.M z)) :
    ∃ e : (↥U × K) ≃ {P : K[X] // Old V (linearAllowed p h d.C d.M) (D+1) P},
      (∀ v a, (e (v,a)).val = d.raw v a) ∧
        ∀ v a, (e (v,a)).val.coeff (D+1) = -a := by
  obtain ⟨e,forward,top⟩ := raised_equiv hq d.monic d.small d.degree test
  let f := d.translated.trans (Equiv.prodCongr d.encode (Equiv.refl K))
  exact ⟨f.trans e,fun v a => forward (d.encode (v - d.offset a)) a,
    fun v a => top (d.encode (v - d.offset a)) a⟩

#print axioms Andreev.Trace.Jump.Core.raw_zero
#print axioms Andreev.Trace.Jump.Core.raw_read
#print axioms Andreev.Trace.Jump.Core.raw_agree
#print axioms Andreev.Trace.Jump.Core.high

end Andreev.Trace.Jump
