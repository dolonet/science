import TraceInput
import ExplicitOrder

namespace Andreev.Cost

open Andreev.Bit DG285.Membership.FieldInput DG29.Presentation

theorem input_of_four {s m k : ℕ} (hm : 0 < m) (hs : 2 ≤ s)
    (size : s ≤ 4 ^ m) (below : k < 4 ^ m) :
    ∃ a : TraceInput, a.s = s ∧ Q a.f = 4 ^ m ∧ a.k = k := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let f := modulus 2 (2 * m)
  have hd : 2 * m ≠ 0 := (Nat.mul_pos (by decide) hm).ne'
  letI : Fact (Irreducible f) := ⟨irreducible 2 (2 * m) hd⟩
  have hq : Q f = 4 ^ m := by
    calc
      Q f = 2 ^ (2 * m) := congrArg (fun d => 2 ^ d) (degree 2 (2 * m))
      _ = 4 ^ m := by rw [pow_mul]; rfl
  let a : TraceInput :=
    { s := s
      p := 2
      f := f
      monic := monic 2 (2 * m)
      k := k
      m := m
      card := hq
      hs := hs
      size := hq.symm ▸ size
      below := hq.symm ▸ below }
  exact ⟨a, rfl, hq, rfl⟩

theorem input_card (a : TraceInput) :
    letI := residueFintype a.f a.monic
    Fintype.card (AdjoinRoot a.f) = Q a.f :=
  card_residue a.f a.monic

#print axioms Andreev.Cost.input_of_four
#print axioms Andreev.Cost.input_card

end Andreev.Cost
