import MembershipField

namespace Andreev.Network

open DG285.Membership DG285.Membership.FieldInput Andreev.Projection Polynomial

/-- On valid field presentations, rejecting the canonical transcript of
the zero polynomial removes precisely the zero solution. -/
theorem zero_certificate {p k : ℕ} [Fact p.Prime] (f : (ZMod p)[X]) (hm : f.Monic)
    [hi : Fact (Irreducible f)] (A : Fin (Q f) → Fin (Q f) → Bool) :
    Nonempty ({g : MatrixSolutions f hm A k // g.val.val ≠ 0} ≃
      {b : Bits (Q f) k // validatedVerifier f A b = true ∧
        b ≠ polynomialBits (index f hm) (k := k) ⟨0, by simp⟩}) := by
  let L := index f hm
  let T := operationTables f A
  let e := acceptingEquiv (k := k) T L (operationTables_correct f hm A)
  let Z : BoundedPolynomial (AdjoinRoot f) k := ⟨0, by simp⟩
  let X := fun b : Bits (Q f) k => (verifier (L.symm 0) k).eval (T.wire b) = true
  let Y := fun b : Bits (Q f) k => b ≠ polynomialBits L Z
  have he (g : MatrixSolutions f hm A k) : g.val.val ≠ 0 ↔ Y (e g).val := by
    change g.val.val ≠ 0 ↔ polynomialBits L g.val ≠ polynomialBits L Z
    rw [ne_eq, ne_eq, (polynomialBits_injective L).eq_iff]
    exact not_congr ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  have hv (b : Bits (Q f) k) : X b ↔ validatedVerifier f A b = true := by
    simp [X,T,L,validatedVerifier, (trialIrreducible_correct _ hm).mpr hi.out,
      zeroIndex_correct f hm]
  exact ⟨(Equiv.subtypeEquiv (p := fun g : Fitting L T k => g.val.val ≠ 0)
    (q := fun b : {b // X b} => Y b.val) e he).trans ((Equiv.subtypeSubtypeEquivSubtypeInter X Y).trans
    (Equiv.subtypeEquivRight (fun b => and_congr_left' (hv b))))⟩

#print axioms zero_certificate

end Andreev.Network
