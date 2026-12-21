import Demand

namespace Andreev.VNP

open DG29.NW MvPolynomial
open scoped Classical

/-- Straight-line circuits with arbitrary fan-out. A binary linear gate abbreviates
two scalar multiplications and an addition. The most recent node has index zero. -/
inductive Program (U R : Type) [Field R] : {n : ℕ} → (Fin n → MvPolynomial U R) → Prop where
  | start (x : Fin 0 → MvPolynomial U R) : Program U R x
  | scalar {n} {x : Fin n → MvPolynomial U R} (p : Program U R x) (c : R) :
      Program U R (Fin.cons (C c) x)
  | input {n} {x : Fin n → MvPolynomial U R} (p : Program U R x) (v : U) :
      Program U R (Fin.cons (X v) x)
  | lin {n} {x : Fin n → MvPolynomial U R} (p : Program U R x) (i j : Fin n) (a b : R) :
      Program U R (Fin.cons (C a * x i + C b * x j) x)
  | mul {n} {x : Fin n → MvPolynomial U R} (p : Program U R x) (i j : Fin n) :
      Program U R (Fin.cons (x i * x j) x)

def CircuitSize {U R : Type} [Field R] (s : ℕ) (f : MvPolynomial U R) : Prop :=
  ∃ (m : ℕ) (x : Fin m → MvPolynomial U R) (i : Fin m), m ≤ s ∧ Program U R x ∧ x i = f

/-- Only the degree of the verifier output is bounded. -/
def CircuitCertificate {V R : Type} [Field R] (s : ℕ) (f : MvPolynomial V R) : Prop :=
  ∃ (A : Type) (_ : Fintype A) (p : MvPolynomial (V ⊕ A) R),
    Fintype.card A ≤ s ∧ CircuitSize s p ∧ p.totalDegree ≤ s ∧ (∑ w, plug w p) = f

def CircuitVNP (R : Type) [Field R] (vars : ℕ → Type) [∀ i, Fintype (vars i)]
    (f : ∀ i, MvPolynomial (vars i) R) : Prop :=
  ∃ c d : ℕ, ∀ i : ℕ, Fintype.card (vars i) ≤ c*(i+1)^d ∧
    CircuitCertificate (c*(i+1)^d) (f i)

theorem CircuitSize.mono {U R : Type} [Field R] {s t : ℕ} {f : MvPolynomial U R}
    (h : CircuitSize s f) (ht : s ≤ t) : CircuitSize t f := by
  obtain ⟨m,x,i,hm,hx,he⟩ := h
  exact ⟨m,x,i,hm.trans ht,hx,he⟩

#print axioms CircuitSize.mono

end Andreev.VNP
