import TourDigits

namespace Andreev.ShortTour

variable {B r : ℕ}

theorem value_lt (a : Fin r → Fin B) : value r a < B ^ r := by
  induction r with
  | zero => simp [value]
  | succ r ih =>
    rw [value, pow_succ, Nat.mul_comm (B ^ r) B]
    calc
      B * value r (Fin.tail a) + (a 0).val <
          B * value r (Fin.tail a) + B := Nat.add_lt_add_left (a 0).isLt _
      _ = B * (value r (Fin.tail a) + 1) := by rw [Nat.mul_add, Nat.mul_one]
      _ ≤ B * B ^ r := Nat.mul_le_mul_left B (ih (Fin.tail a))

theorem value_injective (B r : ℕ) : Function.Injective (value (B := B) r) := by
  induction r with
  | zero =>
    intro a b _
    funext i
    exact Fin.elim0 i
  | succ r ih =>
    intro a b h
    rw [value, value] at h
    have hB : 0 < B := Nat.zero_lt_of_lt (a 0).isLt
    have head : a 0 = b 0 := by
      apply Fin.ext
      have hm := congrArg (fun z => z % B) h
      simpa only [Nat.add_comm (B * _), Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (a 0).isLt, Nat.mod_eq_of_lt (b 0).isLt] using hm
    have tail : Fin.tail a = Fin.tail b := by
      apply ih
      have hd := congrArg (fun z => z / B) h
      simpa only [Nat.mul_add_div hB, Nat.div_eq_of_lt (a 0).isLt,
        Nat.div_eq_of_lt (b 0).isLt, Nat.add_zero] using hd
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail b, head, tail]

theorem value_exists (B r z : ℕ) (hz : z < B ^ r) :
    ∃ a : Fin r → Fin B, value r a = z := by
  induction r generalizing z with
  | zero =>
    refine ⟨Fin.elim0, ?_⟩
    simpa [value, eq_comm] using hz
  | succ r ih =>
    have hB : 0 < B := by
      by_contra h
      simp [Nat.eq_zero_of_not_pos h] at hz
    have hq : z / B < B ^ r :=
      (Nat.div_lt_iff_lt_mul hB).2 (by simpa only [pow_succ] using hz)
    obtain ⟨a, ha⟩ := ih (z / B) hq
    refine ⟨Fin.cons ⟨z % B, Nat.mod_lt z hB⟩ a, ?_⟩
    rw [value, Fin.tail_cons, Fin.cons_zero, ha, Nat.add_comm]
    exact Nat.mod_add_div z B

#print axioms Andreev.ShortTour.value_lt
#print axioms Andreev.ShortTour.value_injective
#print axioms Andreev.ShortTour.value_exists

end Andreev.ShortTour
