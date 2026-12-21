import LowOverflow
import LowLinear
import LowVariable

namespace Andreev.VNP

open MvPolynomial
open scoped Classical

variable {U R : Type} [Field R] {n : ℕ}

/-- Only positive-degree parts are stored. References may coincide. -/
inductive Positive (U R : Type) [Field R] : {n : ℕ} → (Fin n → MvPolynomial U R) → Prop where
  | start (x : Fin 0 → MvPolynomial U R) : Positive U R x
  | zero {n} {x : Fin n → MvPolynomial U R} (p : Positive U R x) :
      Positive U R (Fin.cons 0 x)
  | input {n} {x : Fin n → MvPolynomial U R} (p : Positive U R x) (v : U) :
      Positive U R (Fin.cons (X v) x)
  | lin {n} {x : Fin n → MvPolynomial U R} (p : Positive U R x) (i j : Fin n) (a b : R) :
      Positive U R (Fin.cons (C a * x i + C b * x j) x)
  | mul {n} {x : Fin n → MvPolynomial U R} (p : Positive U R x) (i j : Fin n) :
      Positive U R (Fin.cons (x i * x j) x)

theorem Positive.free {x : Fin n → MvPolynomial U R} (h : Positive U R x) :
    ∀ i, constantCoeff (x i) = 0 := by
  induction h with
  | start => exact fun i => Fin.elim0 i
  | _ =>
    intro i
    cases i using Fin.cases <;> simp_all

noncomputable def demand (x : Fin n → MvPolynomial U R) (e : Fin n → ℕ) :=
  ∏ i, x i ^ e i

def raisePair (e : Fin n → ℕ) (i j : Fin n) (a b : ℕ) (k : Fin n) :=
  e k + (if k = i then a else 0) + (if k = j then b else 0)

def splitWeight (a b : R) (m r : ℕ) : R :=
  a^r * b^(m-r) * (Nat.choose m r : R)

theorem demand_head (p : MvPolynomial U R) (x : Fin n → MvPolynomial U R)
    (e : Fin (n+1) → ℕ) :
    demand (Fin.cons p x) e = p ^ e 0 * demand x (fun i => e i.succ) := by
  simp [demand, Fin.prod_univ_succ]

theorem demand_raise (x : Fin n → MvPolynomial U R) (e : Fin n → ℕ)
    (i j : Fin n) (a b : ℕ) :
    demand x (raisePair e i j a b) = x i ^ a * x j ^ b * demand x e := by
  have move (t : Fin n) (c : ℕ) :
      ∏ k, x k ^ (if k = t then c else 0) = x t ^ c := by
    simp [apply_ite (fun m => _ ^ m)]
  simp only [demand, raisePair, pow_add, Finset.prod_mul_distrib, move]
  ac_rfl

#print axioms Positive.free
#print axioms demand_head
#print axioms demand_raise

end Andreev.VNP
