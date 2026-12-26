import Grid.RouterUniform

/-! Complexity of the complete block transducer, including the header.
The counters range over the actual output length computed by the program.
Only flat arrays and a constant number of registers are used. -/
namespace Grid.Routing
open Grid.Complexity Grid.Complexity.Projection Expr

def Program.runtime (p : Program) (P : Problem) (s : Shape) :=
  let x := env P s 0
  let a := eval x p.first
  let b := eval x p.second
  let n := eval x p.length
  steps x p.first + steps x p.second + steps x p.length + (a+b+1) +
    ∑ j ∈ Finset.range n, (steps (env P s j) p.bit + 3)

def Program.bound (p : Program) :=
  size p.first + size p.second + size p.length + (size p.bit + 4)

variable {P Q : Problem} {A : Layout P} {B : Layout Q} {f : Copy P Q} {p : Program}

theorem time_le (h : Realizes A B f p) (s : Shape) :
    p.runtime P s ≤ p.bound * span Q (f.reduction.shape s) := by
  let x := env P s 0
  let n := eval x p.length
  let m := span Q (f.reduction.shape s)
  let a := size p.first + size p.second + size p.length
  have hh : eval x p.first + eval x p.second + 1 + n = m := by
    have e := (h s).1
    rw [show eval x p.first = _ from congrArg Prod.fst e,
      show eval x p.second = _ from congrArg Prod.snd e,show n = _ from (h s).2.1]
    rfl
  have h1 := Nat.add_le_add (Nat.add_le_add (steps_le x p.first)
    (steps_le x p.second)) (steps_le x p.length)
  have h2 := Finset.sum_le_card_nsmul (Finset.range n)
    (fun j => steps (env P s j) p.bit + 3) (size p.bit+3)
    (fun j _ => Nat.add_le_add_right (steps_le _ _) 3)
  simp only [nsmul_eq_mul,Finset.card_range,Nat.cast_id] at h2
  have h3 := Nat.mul_le_mul_right (size p.bit+3) (show n ≤ m by omega)
  rw [mul_comm m] at h3
  have h4 : a ≤ a*m := Nat.le_mul_of_pos_right _ (by omega)
  change _ ≤ (a+(size p.bit+4))*m
  rw [Nat.add_mul,show size p.bit+4 = size p.bit+3+1 by omega,Nat.succ_mul]
  change steps x p.first + steps x p.second + steps x p.length +
    (eval x p.first+eval x p.second+1) +
    (∑ j ∈ Finset.range n, (steps (env P s j) p.bit + 3)) ≤ _
  dsimp only [a] at *
  omega

theorem runtime (h : Realizes A B f p) :
    Growth (span P) (p.runtime P) := by
  obtain ⟨c,k,hg⟩ := f.reduction.bounded
  refine ⟨p.bound*c,k,fun s => ?_⟩
  rw [Nat.mul_assoc]
  exact (time_le h s).trans (Nat.mul_le_mul_left _ (hg s))

theorem values (h : Realizes A B f p) (e : Expr) :
    ∃ c k : ℕ, ∀ s j, j ≤ eval (env P s 0) p.length →
      eval (env P s j) e + 1 ≤ c * span P s ^ k := by
  obtain ⟨c,k,hg⟩ := f.reduction.bounded
  refine ⟨(c+10)^size e,(k+1)*size e,fun s j hj => ?_⟩
  rw [pow_mul,← mul_pow]
  let m := span P s
  have h1 : 0 < m := by dsimp only [m,span]; omega
  have h2 : span Q (f.reduction.shape s) ≤ c*m^k := hg s
  have h3 : j ≤ c*m^k := by
    rw [(h s).2.1] at hj
    exact hj.trans ((Nat.le_add_left _ _).trans h2)
  have h4 : m ≤ m^(k+1) := by rw [pow_succ]; exact Nat.le_mul_of_pos_left _ (pow_pos h1 _)
  have h5 : c*m^k ≤ c*m^(k+1) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right h1 (by omega))
  have hs : s.1+s.2+1+volume P s = m := rfl
  apply value_le
  · rw [Nat.add_mul]; change 8 ≤ c*m^(k+1) + 10*m^(k+1); omega
  · intro r
    rw [Nat.add_mul]
    change _ < c*m^(k+1) + 10*m^(k+1)
    cases r <;> simp only [Reg.get,env] <;> omega

theorem runtime14 : Growth (span unsat) (gadget.runtime unsat) :=
  runtime (uniform14 none)
theorem runtime15 : Growth (span minimum) (guard.runtime minimum) :=
  runtime (uniform15 false)

end Grid.Routing
