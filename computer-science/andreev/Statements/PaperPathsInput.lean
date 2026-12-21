import BuildField
import OrderTime
import UnaryPrefix
import CandidateCode

namespace Andreev.Paper

open Andreev.Bit DG285.Membership.FieldInput Polynomial

/-- A finite field is specified by its prime and a monic irreducible modulus. -/
structure PathField where
  p : ℕ
  [hp : Fact p.Prime]
  f : Polynomial (ZMod p)
  monic : f.Monic
  [irr : Fact (Irreducible f)]

attribute [instance] PathField.hp PathField.irr

namespace PathField

abbrev q (i : PathField) := Q i.f

def log (i : PathField) := Nat.log 2 i.q + 1

noncomputable def number (i : PathField) : Numbering (AdjoinRoot i.f) :=
  Numbering.ofEquiv (index i.f i.monic)

/-- The prime, degree and order are unary headers. The remaining bits
are the lower coefficients in order, at the common width `p`. -/
noncomputable def word (i : PathField) : List Bool :=
  putPrefix i.p (putPrefix i.f.natDegree (putPrefix i.q (numericTable (lowerArray i.f))))

theorem p_le_q (i : PathField) : i.p ≤ i.q :=
  Nat.le_self_pow i.irr.out.natDegree_pos.ne' _

theorem q_ge_two (i : PathField) : 2 ≤ i.q := i.hp.out.two_le.trans i.p_le_q

theorem log_pos (i : PathField) : 1 ≤ i.log := Nat.succ_le_succ (Nat.zero_le _)

theorem order_le_pow (i : PathField) : i.q ≤ 2 ^ i.log :=
  (Nat.lt_pow_succ_log_self (by decide : 1 < 2) i.q).le

theorem word_length (i : PathField) : i.word.length ≤ 4 * i.q ^ 2 := by
  have hp := i.p_le_q
  have hq := i.q_ge_two
  have hd : i.f.natDegree ≤ i.q := (Nat.lt_pow_self i.hp.out.one_lt i.f.natDegree).le
  have hm := Nat.mul_le_mul hd hp
  have htwo : 2*i.q ≤ i.q*i.q := Nat.mul_le_mul_right _ hq
  simp only [word, putPrefix, List.length_append, List.length_replicate, List.length_cons,
    numericTable_length, pow_two]
  omega

variable {I : Type*} (s : I → PathField)

theorem orderTime : WordTime (fun j => (s j).word) (fun j => marks (s j).q) :=
  (WordTime.self _).skipPrefix.skipPrefix.readPrefix.congr (fun _ => rfl)
    (fun _ => by simp [word])

theorem fieldTime : FieldTime (fun j => (s j).word) (fun j => (s j).number) := by
  have h := WordTime.self (fun j => (s j).word)
  apply extension_field_time (p := fun j => (s j).p) (f := fun j => (s j).f)
    (fun j => (s j).monic) ?_ ?_ ?_ (orderTime s)
  · exact h.readPrefix.congr (fun _ => rfl) (fun _ => by simp [word])
  · exact h.skipPrefix.readPrefix.congr (fun _ => rfl) (fun _ => by simp [word])
  · exact h.skipPrefix.skipPrefix.skipPrefix.congr (fun _ => rfl) (fun _ => by simp [word])

theorem logTime : WordTime (fun j => (s j).word) (fun j => marks (s j).log) :=
  ((orderTime s).logTwo (fun j => (s j).q_ge_two)).add (WordTime.fixed _ (marks 1))

private theorem enough_pow {a : ℕ} (h : 20 ≤ a) : 2 + 400 * (a + 1) ^ 2 ≤ 2 ^ a := by
  induction a, h using Nat.le_induction with
  | base => decide
  | succ a h ih =>
    rw [pow_succ 2 a]
    have step : 2 + 400 * (a + 1 + 1)^2 ≤ (2 + 400 * (a + 1)^2) * 2 := by
      have side : 0 ≤ a * a := Nat.zero_le _
      nlinarith only [h, side]
    exact step.trans (Nat.mul_le_mul_right 2 ih)

theorem enough (i : PathField) (h : 2^20 ≤ i.q) : 2 + 4*(10*i.log)^2 ≤ i.q := by
  have log_ge : 20 ≤ Nat.log 2 i.q := Nat.le_log_of_pow_le (by decide) h
  calc
    2 + 4*(10*i.log)^2 = 2 + 400 * (Nat.log 2 i.q + 1)^2 := by
      rw [log]
      ring
    _ ≤ 2 ^ Nat.log 2 i.q := enough_pow log_ge
    _ ≤ i.q := Nat.pow_log_le_self _ (by omega)

end PathField

#print axioms PathField.word_length
#print axioms PathField.orderTime
#print axioms PathField.fieldTime
#print axioms PathField.logTime
#print axioms PathField.enough

end Andreev.Paper
