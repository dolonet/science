import TransferTune

namespace Andreev.Subfield

variable {F K : Type} [Field F] [Field K] [Algebra F K] [Fintype F] [Fintype K]
  {r : ℕ} {q : Extension F K r} (b : Tune q)

def Tune.line (z : K) := q.σ (z / b.u) = z / b.u

def Tune.test (l z : K) := q.tr (b.coef l * q.σ z / b.u) = 0

theorem Tune.rule {l : K} (hl : q.σ l = l) (y g w : K)
    (link : q.σ w = g + q.σ b.β * y) :
    b.line (g + b.β * y) ∧ b.test l w ↔ g = b.read l y := by
  let c := (g + b.β * y) / b.u
  let s := q.tr (b.coef l * (b.delta * y) / b.u)
  have read : g = b.read l y ↔ c = s := by
    change g = b.u * s - b.β * y ↔ (g + b.β * y) / b.u = s
    rw [eq_sub_iff_add_eq, div_eq_iff b.unit, mul_comm b.u]
  have test (h : q.σ c = c) : b.test l w ↔ c = s := by
    have eq : b.coef l * q.σ w / b.u =
        c * b.coef l - b.coef l * (b.delta * y) / b.u := by
      rw [link]
      dsimp only [c, Tune.delta]
      ring
    rw [Tune.test, eq, q.tr_sub, q.tr_mul h, b.normal hl, mul_one, sub_eq_zero]
  rw [read]
  constructor
  · exact fun ⟨hc,ht⟩ => (test hc).mp ht
  · intro he
    have fix : q.σ c = c := by rw [he]; exact q.tr_fixed _
    exact ⟨fix,(test fix).mpr he⟩

#print axioms Tune.rule

end Andreev.Subfield
