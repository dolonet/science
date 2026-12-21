import ShortRead

namespace Andreev.ShortTour

open Andreev.VNP

variable {B P : ℕ} {X I : Type} {u : X → I → Bool} {a b : X → ℕ}

theorem PairScan.same (ha : PairScan u B P a) (hb : PairScan u B P b) :
    Checks u (4000*(B+1)^2) (fun x => a x = b x) := by
  refine (((ha.1.same hb.1).and (ha.2.same hb.2)).mono ?_).congr ?_
  · nlinarith [Nat.zero_le B, Nat.zero_le (B^2)]
  · intro x
    constructor
    · rintro ⟨hq, hr⟩
      calc
        a x = a x % P + P * (a x / P) := (Nat.mod_add_div _ _).symm
        _ = b x % P + P * (b x / P) := by rw [hq, hr]
        _ = b x := Nat.mod_add_div _ _
    · intro h
      rw [h]
      exact ⟨rfl, rfl⟩

private theorem div_mod_lt {m n p : ℕ} :
    m / p < n / p ∨ (m / p = n / p ∧ m % p < n % p) ↔ m < n := by
  have hm := Nat.mod_add_div m p
  have hn := Nat.mod_add_div n p
  constructor
  · rintro (hq | ⟨hq, hr⟩)
    · exact lt_of_not_ge (fun h => (Nat.not_lt_of_ge (Nat.div_le_div_right h)) hq)
    · rw [hq] at hm
      omega
  · intro h
    rcases lt_or_eq_of_le (Nat.div_le_div_right h.le : m / p ≤ n / p) with hq | hq
    · exact Or.inl hq
    · rw [hq] at hm
      exact Or.inr ⟨hq, by omega⟩

theorem PairScan.lt (ha : PairScan u B P a) (hb : PairScan u B P b) :
    Checks u (4000*(B+1)^2) (fun x => a x < b x) := by
  refine (((ha.1.lt hb.1).or ((ha.1.same hb.1).and (ha.2.lt hb.2))).mono ?_).congr ?_
  · nlinarith [Nat.zero_le B, Nat.zero_le (B^2)]
  · exact fun _ => div_mod_lt

#print axioms Andreev.ShortTour.PairScan.same
#print axioms Andreev.ShortTour.PairScan.lt

end Andreev.ShortTour
