import StorageEquiv

namespace Andreev.Trace

open Polynomial

variable {K I T Y : Type} [Field K] [Fintype I] [AddCommGroup Y]
  {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] [Module (ZMod p) Y]

/-- On a row where `C` and `M` agree and are nonzero, the readout is the
linear combination of the individual fraction labels. -/
theorem read_storage (x : T → K) (Q W B : I → K[X]) (M C : K[X])
    (hC : ∀ t, C.eval (x t) = M.eval (x t)) (hn : ∀ t, M.eval (x t) ≠ 0)
    (hB : ∀ i t, (B i).eval (x t) / M.eval (x t) = (W i).eval (x t) / (Q i).eval (x t))
    (η ℓ : K →ₗ[ZMod p] Y) (he : ∀ z, η (z ^ p - z) = ℓ z)
    (a : I → ZMod p) (Z : K[X]) (eq : M * Z = delta p C (store B a)) (t : T) :
    η (Z.eval (x t) / M.eval (x t) ^ (p - 1)) =
      ∑ i, a i • ℓ ((W i).eval (x t) / (Q i).eval (x t)) := by
  let d := M.eval (x t)
  let s := (store B a).eval (x t)
  have hd : d ≠ 0 := hn t
  have hpow : d ^ (p - 1) * d = d ^ p := by
    rw [← pow_succ, Nat.sub_add_cancel (Fact.out : p.Prime).pos]
  have heval := congrArg (eval (x t)) eq
  simp only [delta, eval_mul, eval_sub, eval_pow, hC t] at heval
  change d * Z.eval (x t) = s ^ p - d ^ (p - 1) * s at heval
  have hread : Z.eval (x t) / d ^ (p - 1) = (s / d) ^ p - s / d := by
    calc
      _ = (d * Z.eval (x t)) / d ^ p := by
        rw [← hpow, mul_comm (d ^ (p - 1)) d, mul_div_mul_left _ _ hd]
      _ = _ := by
        rw [heval, sub_div, div_pow, ← hpow, mul_div_mul_left _ _ (pow_ne_zero _ hd)]
  have hsum : s / d = ∑ i, a i • ((W i).eval (x t) / (Q i).eval (x t)) := by
    change (store B a).eval (x t) / M.eval (x t) = _
    simp only [store, eval_finset_sum, eval_mul, eval_C, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [Algebra.smul_def, mul_div_assoc, hB i t]
  change η (Z.eval (x t) / d ^ (p - 1)) = _
  rw [hread, he, hsum, map_sum]
  simp only [map_smul]

#print axioms read_storage

end Andreev.Trace
