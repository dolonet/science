import LinearPadding
import Fractions

namespace Andreev.Trace.Jump

open Polynomial Andreev.Bit

variable {K : Type} [Field K]

noncomputable def extra (p : ℕ) (M C : K[X]) (a : K) : K[X] :=
  Polynomial.C (a^p) * M^(p-1) - Polynomial.C a * C^(p-1)

theorem mul_extra {p : ℕ} (hp : 0 < p) (M C : K[X]) (a : K) :
    M * extra p M C a = delta p C (Polynomial.C a * M) := by
  calc
    _ = Polynomial.C (a^p) * (M^(p-1)*M) - C^(p-1)*(Polynomial.C a * M) := by
      unfold extra
      ring
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel hp, delta, mul_pow, ← map_pow]

theorem extra_degree {p : ℕ} {M C : K[X]} (hd : M.natDegree ≤ C.natDegree) (a : K) :
    (extra p M C a).natDegree ≤ (p-1)*C.natDegree := by
  refine (natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans (natDegree_pow_le_of_le _ hd)
  · exact (natDegree_C_mul_le _ _).trans natDegree_pow_le

theorem extra_coeff_general {p : ℕ} (hp : 1 < p) {M C : K[X]}
    (hd : M.natDegree < C.natDegree) (a : K) :
    (extra p M C a).coeff ((p-1)*C.natDegree) = -(a * C.leadingCoeff^(p-1)) := by
  have hm : (M^(p-1)).natDegree < (p-1)*C.natDegree := by
    rw [natDegree_pow]
    exact Nat.mul_lt_mul_of_pos_left hd (Nat.sub_pos_of_lt hp)
  have hc : (C^(p-1)).coeff ((p-1)*C.natDegree) = C.leadingCoeff^(p-1) := by
    rw [← natDegree_pow, coeff_natDegree, leadingCoeff_pow]
  simp only [extra, coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt hm, hc,
    mul_zero, zero_sub]

theorem extra_coeff {p : ℕ} (hp : 1 < p) {M C : K[X]} (hC : C.Monic)
    (hd : M.natDegree < C.natDegree) (a : K) :
    (extra p M C a).coeff ((p-1)*C.natDegree) = -a := by
  rw [extra_coeff_general hp hd a, hC.leadingCoeff, one_pow, mul_one]

theorem extra_eval {p : ℕ} {M C : K[X]} {x : K} (hC : C.eval x = M.eval x) (a : K) :
    (extra p M C a).eval x = (a^p-a)*M.eval x^(p-1) := by
  simp only [extra, eval_sub, eval_C_mul, eval_pow, hC, sub_mul]

theorem extra_read {p : ℕ} {M C : K[X]} {x : K} (hC : C.eval x = M.eval x)
    (hM : M.eval x ≠ 0) (a : K) :
    (extra p M C a).eval x / M.eval x^(p-1) = a^p-a := by
  rw [extra_eval hC, mul_div_cancel_right₀ _ (pow_ne_zero _ hM)]

variable [Fintype K] {p h : ℕ} [Fact p.Prime] [CharP K p]

theorem extra_pass (hq : Fintype.card K = p^h) (M C : K[X]) (a : K) :
    Pass p h C (M * extra p M C a) := by
  rw [mul_extra (Fact.out : p.Prime).pos]
  exact pass_delta hq C (Polynomial.C a * M)

end Andreev.Trace.Jump

#print axioms Andreev.Trace.Jump.mul_extra
#print axioms Andreev.Trace.Jump.extra_degree
#print axioms Andreev.Trace.Jump.extra_coeff_general
#print axioms Andreev.Trace.Jump.extra_coeff
#print axioms Andreev.Trace.Jump.extra_eval
#print axioms Andreev.Trace.Jump.extra_read
#print axioms Andreev.Trace.Jump.extra_pass
