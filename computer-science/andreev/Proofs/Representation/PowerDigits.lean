import SmallMultiplier
import HighBits

namespace Andreev.Bit

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {b a l e : I → ℕ}

/-- The state consists of the low bits of the intermediate power.
The base, exponent and width are all computed in unary. -/
theorem WordTime.binaryPower
    (base : WordTime x (fun t => marks (b t)))
    (exponent : WordTime x (fun t => marks (e t)))
    (width : WordTime x (fun t => marks (l t))) :
    WordTime x (fun t => widthBits (b t ^ e t) (l t)) := by
  let v (t : I) (i : ℕ) := widthBits (b t ^ (e t - i)) (l t)
  obtain ⟨p,hp⟩ := width.size
  suffices run : WordTime x (fun t => v t 0) by simpa [v] using run
  refine WordTime.countdown v p exponent ?_ ?_ ?_
  · simpa only [v,Nat.sub_self,pow_zero] using width.oneBits
  · intro t i _
    simpa only [v,widthBits_length,marks_length] using hp t
  · let J := (t : I) × Fin (e t)
    let env (a : J) := x a.1
    let time (a : J) := a.2.val + 1
    let acc (a : J) := v a.1 (time a)
    have factor := (WordTime.env time env acc).trans (base.reindex Sigma.fst)
    refine ((WordTime.acc time env acc).smallMul factor).congr (fun _ => rfl) ?_
    intro a
    have d : e a.1 - a.2.val = e a.1 - time a + 1 := by
      have := a.2.isLt
      dsimp only [time]
      omega
    dsimp only [v]
    rw [d,pow_succ]

theorem power_fits (b e : ℕ) : b ^ e < 2 ^ (b*e+1) := by
  have h := Nat.pow_le_pow_left (Nat.lt_two_pow b).le e
  rw [← pow_mul] at h
  exact lt_of_le_of_lt h (Nat.pow_lt_pow_right (by decide) (Nat.lt_succ_self _))

theorem WordTime.powerBelow
    (base : WordTime x (fun t => marks (b t)))
    (exponent : WordTime x (fun t => marks (e t)))
    (cut : WordTime x (fun t => marks (a t))) :
    WordTime x (fun t => [decide (b t ^ e t < 2 ^ a t)]) := by
  have width := (base.mul exponent).add (WordTime.fixed x (marks 1))
  have digits := base.binaryPower exponent width
  exact digits.ltTwoPow cut (fun t => power_fits (b t) (e t))

#print axioms WordTime.binaryPower
#print axioms power_fits
#print axioms WordTime.powerBelow

end Andreev.Bit
