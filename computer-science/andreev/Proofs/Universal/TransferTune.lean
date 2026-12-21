import OrbitTrace

namespace Andreev.Subfield

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} {q : Extension F K r}

structure Tune (q : Extension F K r) where
  β : K
  γ : K
  u : K
  moved : q.σ β ≠ β
  one : q.tr γ = 1
  unit : u ≠ 0

variable (b : Tune q)

noncomputable def Tune.delta := b.β - q.σ b.β

theorem Tune.delta_ne : b.delta ≠ 0 := sub_ne_zero.mpr b.moved.symm

noncomputable def Tune.coef (l : K) := b.γ + l * b.delta

theorem Tune.normal {l : K} (hl : q.σ l = l) : q.tr (b.coef l) = 1 := by
  rw [Tune.coef, q.tr_add, b.one, q.tr_mul hl, Tune.delta, q.tr_sub, q.tr_conj,
    sub_self,mul_zero,add_zero]

noncomputable def Tune.read (l y : K) :=
  b.u * q.tr (b.coef l * (b.delta * y) / b.u) - b.β * y

theorem Tune.read_add (l y z : K) : b.read l (y+z) = b.read l y + b.read l z := by
  simp only [Tune.read, mul_add, add_div, q.tr_add]
  ring

theorem Tune.read_mul {s : K} (hs : q.σ s = s) (l y : K) :
    b.read l (s*y) = s * b.read l y := by
  have eq : b.coef l * (b.delta * (s*y)) / b.u = s * (b.coef l * (b.delta*y) / b.u) := by
    ring
  rw [Tune.read, eq, q.tr_mul hs, Tune.read]
  ring

theorem Tune.change {l : K} (hl : q.σ l = l) (y : K) :
    b.read l y = b.read 0 y + l * (b.u * q.tr (b.delta^2 * y / b.u)) := by
  have eq : b.coef l * (b.delta*y) / b.u =
      b.coef 0 * (b.delta*y) / b.u + l * (b.delta^2 * y / b.u) := by
    unfold Tune.coef
    ring
  rw [Tune.read, eq, q.tr_add, q.tr_mul hl, Tune.read]
  ring

#print axioms Tune
#print axioms Tune.delta_ne
#print axioms Tune.normal
#print axioms Tune.read_add
#print axioms Tune.read_mul
#print axioms Tune.change

end Andreev.Subfield
