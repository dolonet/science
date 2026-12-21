import TapeVerifier

namespace Andreev.Bit

open DG285.Membership.FieldInput

universe u

variable {I : Type u} {A : Type} [Fintype A] {x : I → List A}
  {p k : I → ℕ} [∀ t, Fact (p t).Prime] {f : ∀ t, Polynomial (ZMod (p t))}
  [∀ t, Fact (Irreducible (f t))] {M : ∀ t, Fin (Q (f t)*Q (f t)) → Bool}
  {nz : I → Bool} {w : I → List Bool}

/-- Verification from a valid presentation, with the size, prime,
degree, cap and modulus coefficients computable from the same input. -/
theorem PolyCost.acceptTape (hm : ∀ t, (f t).Monic) (hf : PolyCost x f)
    (base : WordTime x (fun t => marks (p t)))
    (degree : WordTime x (fun t => marks (f t).natDegree))
    (order : WordTime x (fun t => marks (Q (f t))))
    (cap : WordTime x (fun t => marks (k t)))
    (matrix : WordTime x (fun t => List.ofFn (M t)))
    (mode : WordTime x (fun t => [nz t]))
    (bits : WordTime x w) :
    WordTime x (fun t => [truthBit (AcceptTape (index (f t) (hm t)) (k t) (M t) (nz t) (w t))]) := by
  let e (t : I) := index (f t) (hm t)
  have ops := WordTime.extensionOps hm hf base degree order
  have zero : WordTime x (fun t => marks ((e t).symm 0).val) :=
    (WordTime.fixed x (marks 0)).congr (fun _ => rfl)
      (fun t => congrArg marks (index_zero (f t) (hm t)).symm)
  exact WordTime.acceptTape e order cap zero ops.left ops.right matrix mode bits

#print axioms PolyCost.acceptTape

end Andreev.Bit
