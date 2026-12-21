import PresentedReadout

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial Turing

abbrev InverseAlphabet := (Unit ⊕ Unit ⊕ Bool) ⊕ (Unit ⊕ Unit) ⊕ (Bool ⊕ Bool) ⊕ Bool

/-- All fitting polynomials for the same readable table use the same
field description, addresses and true-list bits. Output is in input-bit order. -/
def InverseBound (m : FinTM2) (i : InverseAlphabet ≃ m.Γ m.k₀) (o : Bool ≃ m.Γ m.k₁)
    (P : Polynomial ℕ) (s : PresentedRead) : Prop :=
  ∀ g : s.spec.Fits,
    Nonempty (TM2OutputsInTime m ((presentationInput ⟨s,g⟩).map i)
      (some ((s.spec.answers g).map o)) (P.eval (Q s.modulus)))

theorem inverse_machine :
    ∃ (m : FinTM2) (_ : ∀ a, Fintype (m.Γ a))
      (i : InverseAlphabet ≃ m.Γ m.k₀) (o : Bool ≃ m.Γ m.k₁) (P : Polynomial ℕ),
      ∀ s, InverseBound m i o P s := by
  obtain ⟨m,fin,i,o,P,run⟩ := presentedReadout.trans (WordTime.reverse _)
  refine ⟨m,fin,i,o,P.comp (C 10 * X^2),?_⟩
  intro s g
  obtain ⟨r⟩ := (run ⟨s,g⟩).2
  rw [List.reverse_reverse] at r
  refine ⟨⟨r.toEvalsTo,r.steps_le_m.trans ?_⟩⟩
  rw [eval_comp,eval_mul,eval_C,eval_pow,eval_X]
  exact poly_eval_mono P (presentation_length ⟨s,g⟩)

/-- The existence, readout and inverse-time parts of Theorem 1.
The readout metadata of the chosen table is part of the input word. -/
theorem prescribed_inverse :
    ∃ (m : FinTM2) (_ : ∀ a, Fintype (m.Γ a))
      (i : InverseAlphabet ≃ m.Γ m.k₀) (o : Bool ≃ m.Γ m.k₁) (P : Polynomial ℕ),
      ∀ {p : ℕ} [Fact p.Prime] (f : Polynomial (ZMod p)) (hf : f.Monic)
        [Fact (Irreducible f)] {s n r k : ℕ}, 2 ≤ s → ∀ c : RawCircuit n r, r ≤ s →
        (48504000000 : ℝ) * s * Real.logb 2 (Q f) ≤ min (k : ℝ) (Real.sqrt (Q f)) →
        k ≤ Q f / 3 →
        ∃ (w : ReadableTable (AdjoinRoot f) k c.accepted) (hk : k < Q f),
          InverseBound m i o P ⟨p,f,hf,k,n,c.accepted,w,hk⟩ := by
  obtain ⟨m,fin,i,o,P,H⟩ := inverse_machine
  refine ⟨m,fin,i,o,P,?_⟩
  intro p hp f hf hi s n r k hs c hr h hu
  letI := residueFintype f hf
  have hc : Fintype.card (AdjoinRoot f) = Q f := card_residue f hf
  have hq : 1 < Q f := hc ▸ (Fintype.one_lt_card (α := AdjoinRoot f))
  obtain ⟨w⟩ := prescribed_field hs c hr (AdjoinRoot f) (by rwa [hc]) (by rwa [hc])
  exact ⟨w,by omega,H _⟩

#print axioms InverseBound
#print axioms inverse_machine
#print axioms prescribed_inverse

end Andreev.Bit
