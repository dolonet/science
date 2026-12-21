import ChosenField

namespace Andreev.Bit

open Andreev.Network

def primeAbove (a : ℕ) : FieldChoice :=
  @FieldChoice.mk (nextPrime a) ⟨(nextPrime_spec _).1⟩ 1 (by decide)

def powerAbove (p : ℕ) [hp : Fact p.Prime] (a : ℕ) (ha : 2 ≤ a) : FieldChoice :=
  ⟨p,Nat.clog p (a+1),Nat.clog_pos hp.out.one_lt (by omega)⟩

theorem primeAbove_bounds {a : ℕ} (ha : 2 ≤ a) :
    (primeAbove a).q.Prime ∧ a < (primeAbove a).q ∧ (primeAbove a).q ≤ 2*a := by
  simpa only [FieldChoice.q,primeAbove,pow_one] using nextPrime_bounds ha

theorem powerAbove_bounds (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (ha : 2 ≤ a) :
    a < (powerAbove p a ha).q ∧ (powerAbove p a ha).q ≤ p*a ∧
    ∀ j, a < p^j → (powerAbove p a ha).d ≤ j := by
  have hb := hp.out.one_lt
  have h : 1 < a+1 := by omega
  have pos := Nat.clog_pos hb h
  refine ⟨Nat.le_pow_clog hb _,?_,fun j hj => (Nat.le_pow_iff_clog_le hb).mp hj⟩
  change p ^ Nat.clog p (a+1) ≤ p*a
  calc
    _ = p * p ^ (Nat.clog p (a+1)).pred := by
      rw [← pow_succ', show (Nat.clog p (a+1)).pred + 1 = Nat.clog p (a+1) from
        Nat.succ_pred_eq_of_pos pos]
    _ ≤ p*a := Nat.mul_le_mul_left _ (Nat.le_of_lt_succ (Nat.pow_pred_clog_lt_self hb h))

variable {I : Type*} {A : Type} [Fintype A] {x : I → List A}
  {s : I → ℕ} {k : ℕ → ℕ}

/-- Write the prime, degree, lower coefficients of the first modulus,
order and cap, using the least prime strictly above the target. -/
theorem WordTime.primeSetup (B : ℕ) (size : WordTime x (fun i => marks (s i)))
    (hs : ∀ i, 2 ≤ s i) (cap : WordTime marks (fun q => marks (k q))) :
    WordTime x (fun i => (primeAbove (Andreev.Network.target B (s i))).word k) := by
  have prime := (WordTime.target B size hs).nextPrime (fun i => (target_bounds B (hs i)).2.1)
  exact WordTime.fieldChoice _ prime (WordTime.fixed x (marks 1))
    (prime.congr (fun _ => rfl) (by intro i; simp [FieldChoice.q,primeAbove])) cap

/-- Use the least power of the fixed prime strictly above the target,
including when the target itself is a power. -/
theorem WordTime.powerSetup (p B : ℕ) [hp : Fact p.Prime]
    (size : WordTime x (fun i => marks (s i)))
    (hs : ∀ i, 2 ≤ s i) (cap : WordTime marks (fun q => marks (k q))) :
    WordTime x (fun i => (powerAbove p (Andreev.Network.target B (s i))
      (target_bounds B (hs i)).2.1).word k) := by
  have base := WordTime.fixed x (marks p)
  have value := (WordTime.target B size hs).add (WordTime.fixed x (marks 1))
  have ge (i : I) := (target_bounds B (hs i)).2.1.trans (Nat.le_succ _)
  have prime (_ : I) := hp.out.two_le
  exact WordTime.fieldChoice _ base (base.clogBase value prime ge)
    (base.powerOrder value prime ge) cap

#print axioms primeAbove_bounds
#print axioms powerAbove_bounds
#print axioms WordTime.primeSetup
#print axioms WordTime.powerSetup

end Andreev.Bit
