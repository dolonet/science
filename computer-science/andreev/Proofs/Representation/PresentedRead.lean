import UniformReadout
import MembershipField

namespace Andreev.Bit

open Andreev.Network DG285.Membership.FieldInput Polynomial

/-- An irreducible monic polynomial presents the field. Its degree
and lower coefficients will be supplied as part of the word. -/
structure PresentedRead where
  p : ℕ
  [hp : Fact p.Prime]
  modulus : Polynomial (ZMod p)
  monic : modulus.Monic
  [irr : Fact (Irreducible modulus)]
  k : ℕ
  n : ℕ
  accepts : (Fin n → Bool) → Prop
  w : ReadableTable (AdjoinRoot modulus) k accepts
  lt : k < Q modulus

attribute [instance] PresentedRead.hp PresentedRead.irr

noncomputable def PresentedRead.spec (s : PresentedRead) : ReadSpec := by
  classical
  exact ⟨AdjoinRoot s.modulus, Q s.modulus, s.k, s.n, s.accepts,
    index s.modulus s.monic, s.w, s.lt⟩

abbrev PresentedInstance := (s : PresentedRead) × s.spec.Fits

def PresentedRead.degree (s : PresentedRead) := s.modulus.natDegree

theorem PresentedRead.positive (s : PresentedRead) : 0 < s.degree :=
  Nat.pos_of_ne_zero (fun h => s.irr.out.not_unit ((s.monic.natDegree_eq_zero_iff_eq_one.mp h).symm ▸ isUnit_one))

theorem PresentedRead.base_le (s : PresentedRead) : s.p ≤ s.spec.q :=
  Nat.le_self_pow s.positive.ne' _

theorem PresentedRead.degree_le (s : PresentedRead) : s.degree ≤ s.spec.q :=
  (Nat.lt_pow_self s.hp.out.one_lt s.degree).le

#print axioms PresentedRead.spec
#print axioms PresentedRead.base_le
#print axioms PresentedRead.degree_le

end Andreev.Bit
