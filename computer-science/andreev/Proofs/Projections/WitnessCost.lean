import DegreeWindow

namespace Andreev.VNP

open DG285.HCVerifier MvPolynomial
open scoped Classical

variable {X I V R : Type} [Field R]

def Atom (a : MvPolynomial V R) : Prop :=
  (∃ r : R, a = C r) ∨ ∃ v, a = MvPolynomial.X v

/-- A Boolean formula with free inputs read from an arbitrary parameter. -/
def Checks (read : X → I → Bool) (s : ℕ) (p : X → Prop) : Prop :=
  ∃ f : Formula I, f.gates ≤ s ∧ ∀ x, f.eval (read x) = true ↔ p x

/-- Auxiliary bits have atomic weights. Free inputs contribute no weight. -/
def HasSum (read : X → I → Bool) (s : ℕ) (g : X → MvPolynomial V R) : Prop :=
  ∃ (Z : Type) (_ : Fintype Z) (f : Formula (I ⊕ Z)) (a : Z → Bool → MvPolynomial V R),
    Fintype.card Z + f.gates ≤ s ∧ (∀ i b, Atom (a i b)) ∧ ∀ x,
      (∑ z : Z → Bool, if f.eval (Sum.elim (read x) z) then ∏ i, a i (z i) else 0) = g x

theorem HasSum.mono {read : X → I → Bool} {s t : ℕ} {g : X → MvPolynomial V R}
    (h : HasSum read s g) (ht : s ≤ t) : HasSum read t g := by
  obtain ⟨Z, hz, f, a, sz, ha, e⟩ := h
  exact ⟨Z, hz, f, a, sz.trans ht, ha, e⟩

theorem Atom.one : Atom (1 : MvPolynomial V R) := Or.inl ⟨1, (map_one C).symm⟩

#print axioms HasSum.mono
#print axioms Atom.one

end Andreev.VNP
