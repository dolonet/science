import BoundedWitness
import UnaryPrefix

namespace Andreev.Bit

open Polynomial

abbrev BitRelation := List Bool → List Bool → Prop

/-- A deterministic verifier on *all* pairs of bit strings. The two
words in the input are distinguished by a tag on each bit. -/
def VerifierTime (R : BitRelation) : Prop :=
  WordTime (fun t : List Bool × List Bool => wordPair t.1 t.2)
    (fun t => [truthBit (R t.1 t.2)])

/-- Exactly p(n) binary choices, followed by deterministic verification. -/
def FixedVerifier (p : Polynomial ℕ) (R : BitRelation) : Prop :=
  VerifierTime R ∧ ∀ x w, R x w → w.length = p.eval x.length

def InNP (L : List Bool → Prop) : Prop :=
  ∃ (p : Polynomial ℕ) (R : BitRelation), FixedVerifier p R ∧ ∀ x, L x ↔ ∃ w, R x w

def InSharpP (F : List Bool → ℕ) : Prop :=
  ∃ (p : Polynomial ℕ) (R : BitRelation), FixedVerifier p R ∧
    ∀ x, F x = Nat.card {b : Fin (p.eval x.length) → Bool // R x (List.ofFn b)}

theorem VerifierTime.run {R : BitRelation} (h : VerifierTime R)
    {I : Type*} {A : Type} [Fintype A] {x : I → List A} {a b : I → List Bool}
    (l : WordTime x a) (r : WordTime x b) :
    WordTime x (fun i => [truthBit (R (a i) (b i))]) :=
  (l.pair r).trans (WordTime.reindex h (fun i => (a i,b i)))

theorem WordTime.poly {I : Type*} {A : Type} [Fintype A] {x : I → List A} {n : I → ℕ}
    (h : WordTime x (fun i => marks (n i))) (p : Polynomial ℕ) :
    WordTime x (fun i => marks (p.eval (n i))) := by
  induction p using Polynomial.induction_on' with
  | h_add p q hp hq => simpa only [eval_add] using hp.add hq
  | h_monomial a c =>
    simp only [eval_monomial]
    induction a with
    | zero => simpa using WordTime.fixed x (marks c)
    | succ a ih => simpa only [pow_succ,mul_assoc] using ih.mul h

/-- The gap to the length bound determines the entire prefix. -/
def padded (R : BitRelation) (p : Polynomial ℕ) : BitRelation :=
  fun x b => ∃ w, R x w ∧ padWitness (p.eval x.length) w = b

theorem padded_iff (R : BitRelation) (p : Polynomial ℕ) (x b : List Bool) :
    padded R p x b ↔ R x (skipPrefix b) ∧ padWitness (p.eval x.length) (skipPrefix b) = b := by
  constructor
  · rintro ⟨w,h,rfl⟩
    have e : skipPrefix (padWitness (p.eval x.length) w) = w := skipPrefix_put _ _
    rw [e]
    exact ⟨h,rfl⟩
  · exact fun h => ⟨_,h⟩

#print axioms VerifierTime
#print axioms FixedVerifier
#print axioms InNP
#print axioms InSharpP
#print axioms VerifierTime.run
#print axioms WordTime.poly
#print axioms padded_iff

end Andreev.Bit
