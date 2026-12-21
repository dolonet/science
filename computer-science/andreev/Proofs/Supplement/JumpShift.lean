import JumpExtra

namespace Andreev.Trace.Jump

open Polynomial Andreev.Bit

variable {K : Type} [Field K] [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p]

theorem extra_add (M C : K[X]) (a b : K) :
    extra p M C (a+b) = extra p M C a + extra p M C b := by
  simp only [extra, add_pow_char, map_add, add_mul]
  abel

theorem raw_prime_shift [Algebra (ZMod p) K] {M C : K[X]} {x : K}
    (hC : C.eval x = M.eval x) (a : K) (s : ZMod p) :
    (extra p M C (a + algebraMap (ZMod p) K s)).eval x =
      (extra p M C a).eval x := by
  have hs : (algebraMap (ZMod p) K s)^p = algebraMap (ZMod p) K s := by
    rw [← map_pow, ZMod.pow_card]
  rw [extra_add, eval_add, extra_eval hC (algebraMap (ZMod p) K s), hs, sub_self,
    zero_mul, add_zero]

theorem padded_prime_shift [Algebra (ZMod p) K] {M C : K[X]} {x : K}
    (hC : C.eval x = M.eval x) (P L : K[X]) (a : K) (s : ZMod p) :
    (L * (P + extra p M C (a + algebraMap (ZMod p) K s))).eval x =
      (L * (P + extra p M C a)).eval x := by
  simp only [eval_mul, eval_add, raw_prime_shift hC a s]

theorem read_after_add [Algebra (ZMod p) K] {Y : Type} [AddCommGroup Y] [Module (ZMod p) Y]
    (η ℓ : K →ₗ[ZMod p] Y) (he : ∀ a, η (a^p-a) = ℓ a) {M C : K[X]}
    {x : K} (hC : C.eval x = M.eval x) (hm : M.eval x ≠ 0) (P : K[X]) (a : K) :
    η ((P+extra p M C a).eval x / M.eval x^(p-1)) =
      η (P.eval x / M.eval x^(p-1)) + ℓ a := by
  rw [eval_add, add_div, map_add, extra_read hC hm, he]

theorem const_mem_labels {F Y I J T : Type} [Field F] [AddCommGroup Y] [Module F Y]
    (l : T → I) (r : T → J) (y : Y) :
    (fun _ : T => y) ∈ labels F Y l r := by
  apply (show LinearMap.range (pullLabels F Y l) ≤ labels F Y l r from le_sup_left)
  exact ⟨fun _ => y, rfl⟩

end Andreev.Trace.Jump

#print axioms Andreev.Trace.Jump.extra_add
#print axioms Andreev.Trace.Jump.raw_prime_shift
#print axioms Andreev.Trace.Jump.padded_prime_shift
#print axioms Andreev.Trace.Jump.read_after_add
#print axioms Andreev.Trace.Jump.const_mem_labels
