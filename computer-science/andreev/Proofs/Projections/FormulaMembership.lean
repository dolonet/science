import ArithmeticProgram
import TreeProgram

namespace Andreev.VNP

open DG29.NW MvPolynomial

theorem CircuitCertificate.mono {V R : Type} [Field R] {s t : ℕ} {f : MvPolynomial V R}
    (h : CircuitCertificate s f) (ht : s ≤ t) : CircuitCertificate t f := by
  obtain ⟨I, hI, p, hc, hp, hd, he⟩ := h
  exact ⟨I, hI, p, hc.trans ht, hp.mono ht, hd.trans ht, he⟩

/-- Compile the verifier without changing its witness variables or polynomial. -/
theorem certificate_to_circuit
    {V R : Type} [Field R] {s : ℕ} {f : MvPolynomial V R}
    (h : Certificate s f) : CircuitCertificate (2*s) f := by
  obtain ⟨I, hI, p, hc, hp, hd, he⟩ := h
  have hs : s ≤ 2*s := by omega
  exact ⟨I, hI, p, hc.trans hs, tree_program hp, hd.trans hs, he⟩

theorem formula_membership
    {R : Type} [Field R] {A : ℕ → Type} [∀ i, Fintype (A i)]
    {p : ∀ i, MvPolynomial (A i) R} (h : FormulaVNP R A p) : CircuitVNP R A p := by
  obtain ⟨c, d, h⟩ := h
  refine ⟨2*c, d, fun i => ?_⟩
  obtain ⟨hv, hp⟩ := h i
  rw [mul_assoc]
  exact ⟨hv.trans (by omega), certificate_to_circuit hp⟩

#print axioms Andreev.VNP.CircuitCertificate.mono
#print axioms Andreev.VNP.certificate_to_circuit
#print axioms Andreev.VNP.formula_membership

end Andreev.VNP
