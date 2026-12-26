module

public import Wagstaff.Parity

@[expose] public section

namespace Wagstaff

/-- Binary length b is specified by consecutive powers of two. -/
abbrev HasBits (x b : ℕ) : Prop := 0 < b ∧ 2 ^ (b - 1) ≤ x ∧ x < 2 ^ b

/-- All six columns of a printed row, including the list length and
the residue of the leading digit. -/
abbrev TableRow (p : ℕ) (L : List ℕ) (k b n f r : ℕ) : Prop :=
  let N := number p
  let F := 2 * p * L.prod
  let B := F / L.getLast?.getD 0
  L.Nodup ∧ L.length = k ∧ HasBits (B ^ 3) b ∧ HasBits N n ∧
  HasBits (F ^ 3) f ∧ N / F ^ 2 % 8 = r

/-- A zero residue would give gcd(0,N)=N under truncated subtraction.
It cannot pass, so a successful check implies the exact integer test. -/
private theorem gcd_of_residue {a N : ℕ} (hN : 1 < N)
    (test : (a % N - 1).gcd N = 1) : (a - 1).gcd N = 1 := by
  have pos : 1 ≤ a % N := by
    by_contra! h
    rw [show a % N = 0 by omega, Nat.zero_sub, Nat.gcd_zero_left] at test
    omega
  rwa [Nat.gcd_comm, Nat.gcd_def, ite_eq_right (by omega), ← Nat.mod_sub_of_le pos]

/-- Every large power here is reduced by the kernel using powModK. -/
noncomputable def parityChecks (p : ℕ) (L : List ℕ) : Bool :=
  let N := number p
  let F := 2 * p * L.prod
  (N.pred.mod F).beq 0 && N.blt (F.pow 3) && ((N.div (F.pow 2)).mod 2).beq 1 &&
    (powModK 3 N.pred N).beq 1 &&
    L.all fun q => !(q.beq 2) && !(q.beq p) &&
      ((powModK 3 (N.pred.div q) N).pred.gcd N).beq 1

/-- Convert a kernel evaluation into precisely the hypotheses of the criterion. -/
theorem parity_of_checks {p : ℕ} {L : List ℕ} (hp : p.Prime) (hp3 : 3 < p)
    (primes : ∀ q ∈ L, Nat.Prime q) (checks : parityChecks p L) : Nat.Prime (number p) := by
  have hN : 1 < number p := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hp3.le
    unfold number
    omega
  simp only [parityChecks, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, Nat.mod_eq_mod,
    Nat.pred_eq_sub_one, Nat.pow_eq, Nat.div_eq_div, List.all_eq_true, Bool.not_eq_true',
    powModK_eq] at checks
  obtain ⟨⟨⟨⟨split, bound⟩, digit⟩, fermat⟩, each⟩ := checks
  exact parity_criterion (L := L) hp hp3 (fun q h => ⟨primes q h,
      Nat.ne_of_beq_eq_false (each q h).1.1, Nat.ne_of_beq_eq_false (each q h).1.2⟩)
    (Nat.dvd_iff_mod_eq_zero.mpr split) bound (fermat.trans (Nat.mod_eq_of_lt hN).symm)
    (fun q h => gcd_of_residue hN (each q h).2) digit

end Wagstaff
