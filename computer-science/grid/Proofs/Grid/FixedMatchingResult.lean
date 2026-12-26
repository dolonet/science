import Grid.FixedMatchingFiles

/-! A fixed finite reducer for each NP source, shared by both modes.
The verifier input is the full rectangular language, including malformed
files. The image of the reducer always has one positive side. -/
namespace Grid.FixedMatching
open Languages BudgetVerify FixedCheck FiniteProgram
variable {L : Language}

theorem bit_program {f : Bits → Bits} (hf : Realized f) :
    ∃ p : Code Bits Bits, p.safe ∧ ∃ K d : ℕ, ∀ x : Bits,
      (p.exec x).1 = f x ∧
      (p.exec x).1.length + (p.exec x).2 ≤ K*(x.length+1)^d := by
  obtain ⟨p,hp,K,d,h⟩ := hf.polynomial
  refine ⟨p,hp,K*2^d,d,fun x => ⟨(h x).1,?_⟩⟩
  have hh := (h x).2
  rw [bits_width,bits_width] at hh
  rw [(h x).1,Nat.mul_assoc,← Nat.mul_pow]
  exact (le_trans (by omega) hh).trans (Nat.mul_le_mul_left K
    (Nat.pow_le_pow_left (by omega) d))

theorem reduction (h : InNP L) :
    ∃ p : Code Bits Bits, p.safe ∧ ∃ K d : ℕ, ∀ x : Bits,
      let r := p.exec x
      r.1.length+r.2 ≤ K*(x.length+1)^d ∧
      (∃ b, readRect r.1 = some b ∧ b.sides.length = 1) ∧
      ∀ full, L x ↔ positiveBudget full r.1 := by
  obtain ⟨q,a,⟨S⟩⟩ := h
  obtain ⟨p,hp,K,d,hk⟩ := bit_program (framed_code S)
  refine ⟨p,hp,K,d,fun x => ⟨(hk x).2,?_⟩⟩
  rw [(hk x).1]
  exact one_axis S x

theorem proposition17 (full : Bool) :
    Certified (positiveBudget full) ∧
    ∀ A : Language, InNP A →
      ∃ p : Code Bits Bits, p.safe ∧ ∃ K d : ℕ, ∀ x : Bits,
        let r := p.exec x
        r.1.length+r.2 ≤ K*(x.length+1)^d ∧
        (∃ b, readRect r.1 = some b ∧ b.sides.length = 1) ∧
        (A x ↔ positiveBudget full r.1) := by
  refine ⟨FixedDecisions.certificate false full,fun A h => ?_⟩
  obtain ⟨p,hp,K,d,hk⟩ := reduction h
  exact ⟨p,hp,K,d,fun x => ⟨(hk x).1,(hk x).2.1,(hk x).2.2 full⟩⟩

end Grid.FixedMatching
